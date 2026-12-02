import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127841__k13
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

def w0 : Nat := 0xa0a0a0a0a0a0a0a0
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xa0a0a0a0a0a0a0a
def w5 : Nat := 0x5050505050505050
def w6 : Nat := 0xdcdcdcdcdcdcdcdc
def w7 : Nat := 0xbabababababababa
def w8 : Nat := 0xfafafafafafafafa
def w9 : Nat := 0xfcfcfcfcfcfcfcfc
def w10 : Nat := 0x3030303030303030
def w11 : Nat := 0xf4f4f4f4f4f4f4f4
def w12 : Nat := 0xaeaeaeaeaeaeaeae
def w13 : Nat := 0xeeeeeeeeeeeeeeee
def w14 : Nat := 0x4444444444444444
def w15 : Nat := 0xc0c0c0c0c0c0c0c
def w16 : Nat := 0x8888888888888888
def w17 : Nat := 0x2222222222222222
def w18 : Nat := 0xf2f2f2f2f2f2f2f2
def w19 : Nat := 0xcececececececece
def w20 : Nat := 0xc8c8c8c8c8c8c8c8
def w21 : Nat := 0xb0b0b0b0b0b0b0b0
def w22 : Nat := 0xeaeaeaeaeaeaeaea
def w23 : Nat := 0xc0c0c0c0c0c0c0c0
def w24 : Nat := 0x7070707070707070
def w25 : Nat := 0x4c4c4c4c4c4c4c4c
def w26 : Nat := 0xff00ff00ff00ff00
def w27 : Nat := 0xee00ee00ee00ee
def w28 : Nat := 0xffaaffaaffaaffaa
def w29 : Nat := 0xffccffccffccffcc
def w30 : Nat := 0xddccddccddccddcc
def w31 : Nat := 0x5500550055005500
def w32 : Nat := 0xff50ff50ff50ff50
def w33 : Nat := 0xaf00af00af00af00
def w34 : Nat := 0xef40ef40ef40ef40
def w35 : Nat := 0x1010101010101010
def w36 : Nat := 0x4040404040404040
def w37 : Nat := 0xf000f000f000f000
def w38 : Nat := 0xf000f000f000f0
def w39 : Nat := 0x3300330033003300
def w40 : Nat := 0xbbaabbaabbaabbaa
def w41 : Nat := 0xb8f8b8f8b8f8b8f8
def w42 : Nat := 0xcc00cc00cc00cc00
def w43 : Nat := 0xfcf0fcf0fcf0fcf0
def w44 : Nat := 0x30f030f030f030f0
def w45 : Nat := 0xccc0ccc0ccc0ccc0
def w46 : Nat := 0xc0ccc0ccc0ccc0cc
def w47 : Nat := 0xfff0fff0fff0fff0
def w48 : Nat := 0xf000f000f000f00
def w49 : Nat := 0xc000c000c000c00
def w50 : Nat := 0xf300f300f300f300
def w51 : Nat := 0xf0fcf0fcf0fcf0fc
def w52 : Nat := 0xcc00cc00cc00cc
def w53 : Nat := 0xf0fef0fef0fef0fe
def w54 : Nat := 0xfa00fa00fa00fa
def w55 : Nat := 0x3232323232323232
def w56 : Nat := 0x3322332233223322
def w57 : Nat := 0xfc00fc00fc00fc
def w58 : Nat := 0x30ba30ba30ba30ba
def w59 : Nat := 0x3330333033303330
def w60 : Nat := 0xbbbabbbabbbabbba
def w61 : Nat := 0xfefefefefefefefe
def w62 : Nat := 0xe0e0e0e0e0e0e0e
def w63 : Nat := 0xffeeffeeffeeffee
def w64 : Nat := 0xfffafffafffafffa
def w65 : Nat := 0xf0a0f0a0f0a0f0a
def w66 : Nat := 0xaa00aa00aa00aa
def w67 : Nat := 0x5454545454545454
def w68 : Nat := 0xfffcfffcfffcfffc
def w69 : Nat := 0x5544554455445544
def w70 : Nat := 0xf0c0f0c0f0c0f0c
def w71 : Nat := 0x5550555055505550
def w72 : Nat := 0xfcccfcccfcccfccc
def w73 : Nat := 0xffff0000ffff0000
def w74 : Nat := 0xaa00aa00aa00aa00
def w75 : Nat := 0xdd00dd00dd00dd00
def w76 : Nat := 0xf0f0fcfcf0f0fcfc
def w77 : Nat := 0xffffdd00ffffdd00
def w78 : Nat := 0x50f054fc50f054fc
def w79 : Nat := 0x54fc54fc54fc54fc
def w80 : Nat := 0xfa00fa00fa00fa00
def w81 : Nat := 0xffffc800ffffc800
def w82 : Nat := 0x5500770055007700
def w83 : Nat := 0xffffaa00ffffaa00
def w84 : Nat := 0xffffccccffffcccc
def w85 : Nat := 0xaaaa2222aaaa2222
def w86 : Nat := 0x5500dd005500dd00
def w87 : Nat := 0xff003300ff003300
def w88 : Nat := 0xffff8800ffff8800
def w89 : Nat := 0xfefc0000fefc
def w90 : Nat := 0xeecc0000eecc
def w91 : Nat := 0xaaffaa00aaffaa00
def w92 : Nat := 0xf000f0f0f000f0f0
def w93 : Nat := 0xf2f0f2f0f2f0f2f0
def w94 : Nat := 0xf200f2f0f200f2f0
def w95 : Nat := 0x2200220022002200
def w96 : Nat := 0x55ff44cc55ff44cc
def w97 : Nat := 0xfaf0faf0faf0faf0
def w98 : Nat := 0xff00cc00ff00cc00
def w99 : Nat := 0xfaf0fefcfaf0fefc
def w100 : Nat := 0xcccc0000cccc
def w101 : Nat := 0xfaf00000faf0
def w102 : Nat := 0x50f050f050f050f0
def w103 : Nat := 0x50f0dcfc50f0dcfc
def w104 : Nat := 0x5000dc005000dc00
def w105 : Nat := 0xfcfc0000fcfc
def w106 : Nat := 0xaa002200aa002200
def w107 : Nat := 0xf800f800f800f800
def w108 : Nat := 0xf8f8f8f8f8f8f8f8
def w109 : Nat := 0x7700770077007700
def w110 : Nat := 0xff008800ff008800
def w111 : Nat := 0xffff8888ffff8888
def w112 : Nat := 0xf200f200f200f200
def w113 : Nat := 0xf2f20000f2f2
def w114 : Nat := 0xffff2222ffff2222
def w115 : Nat := 0xff002200ff002200
def w116 : Nat := 0xffff0c0cffff0c0c
def w117 : Nat := 0xc800c800c800c800
def w118 : Nat := 0x4fc04fc04fc04fc
def w119 : Nat := 0x44cc44cc44cc44cc
def w120 : Nat := 0xff00aa00ff00aa00
def w121 : Nat := 0xfaf03230faf03230
def w122 : Nat := 0xaaaa8888aaaa8888
def w123 : Nat := 0xaa00eeccaa00eecc
def w124 : Nat := 0xfafaf8f8fafaf8f8
def w125 : Nat := 0xff00dd00ff00dd00
def w126 : Nat := 0xfaf0f2f0faf0f2f0
def w127 : Nat := 0xfaf0ba30faf0ba30
def w128 : Nat := 0xf8f0f8f0f8f0f8f0
def w129 : Nat := 0xff000000ff000000
def w130 : Nat := 0x8800880088008800
def w131 : Nat := 0xeecceecceecceecc
def w132 : Nat := 0xfefcfefcfefcfefc
def w133 : Nat := 0xf0f0fefcf0f0fefc
def w134 : Nat := 0xff000000ff0000
def w135 : Nat := 0xffff2200ffff2200
def w136 : Nat := 0xf4fcf4fcf4fcf4fc
def w137 : Nat := 0xfc00fc00fc00fc00
def w138 : Nat := 0xae0cae0cae0cae0c
def w139 : Nat := 0x3230323032303230
def w140 : Nat := 0xaf00af00af00af0
def w141 : Nat := 0xfe00fe00fe00fe00
def w142 : Nat := 0xfb00fb00fb00fb00
def w143 : Nat := 0xaa008800aa008800
def w144 : Nat := 0xfffffaf0fffffaf0
def w145 : Nat := 0xff00fa00ff00fa00
def w146 : Nat := 0xf0faf000f0faf0
def w147 : Nat := 0xffff0a00ffff0a00
def w148 : Nat := 0xffaa0000ffaa00
def w149 : Nat := 0xf000fa00f000fa00
def w150 : Nat := 0xf0f0faf0f0f0faf0
def w151 : Nat := 0xff00fc00ff00fc00
def w152 : Nat := 0xff000300ff000300
def w153 : Nat := 0xff000c00ff000c00
def w154 : Nat := 0xf000f300f000f300
def w155 : Nat := 0xfaf0f8f0faf0f8f0
def w156 : Nat := 0xffffeeccffffeecc
def w157 : Nat := 0xf0f0f2f0f0f0f2f0
def w158 : Nat := 0xfffffcfcfffffcfc
def w159 : Nat := 0xf0f0c0c0f0f0c0c
def w160 : Nat := 0xf000fc00f000fc00
def w161 : Nat := 0xff000000ff00
def w162 : Nat := 0xf0fcf4fcf0fcf4fc
def w163 : Nat := 0xffffcc00ffffcc00
def w164 : Nat := 0xa0a0a8a8a0a0a8a8
def w165 : Nat := 0xf8f80000f8f8
def w166 : Nat := 0x770000007700
def w167 : Nat := 0xfd00fd00fd00fd00
def w168 : Nat := 0xffff0202ffff0202
def w169 : Nat := 0x202020202020202
def w170 : Nat := 0xdd000000dd00
def w171 : Nat := 0xcd00cd00cd00cd00
def w172 : Nat := 0x32fa32fa32fa32fa
def w173 : Nat := 0x4cc04cc04cc04cc
def w174 : Nat := 0xa000a000a000a00
def w175 : Nat := 0xff00f500ff00f500
def w176 : Nat := 0xa0a02020a0a0202
def w177 : Nat := 0xacacacacacacacac
def w178 : Nat := 0xffffaaaaffffaaaa
def w179 : Nat := 0x3333222233332222
def w180 : Nat := 0x222200002222
def w181 : Nat := 0xf0f03030f0f03030
def w182 : Nat := 0xe0c0e0c0e0c0e0c
def w183 : Nat := 0xffff44ccffff44cc
def w184 : Nat := 0xfffff0f0fffff0f0
def w185 : Nat := 0xc8c0c8c0c8c0c8c0
def w186 : Nat := 0x40c040c040c040c
def w187 : Nat := 0xcecccecccecccecc
def w188 : Nat := 0xaa000000aa00
def w189 : Nat := 0x3333220033332200
def w190 : Nat := 0xf0f0a000f0f0a00
def w191 : Nat := 0xcccceecccccceecc
def w192 : Nat := 0x220000002200
def w193 : Nat := 0xf8fcf8fcf8fcf8fc
def w194 : Nat := 0x33ff22aa33ff22aa
def w195 : Nat := 0xcc00dd00cc00dd00
def w196 : Nat := 0xcc008800cc008800
def w197 : Nat := 0xffcceeccffcceecc
def w198 : Nat := 0xcc44cc00cc44cc
def w199 : Nat := 0x3300220033002200
def w200 : Nat := 0xaaaa0000aaaa
def w201 : Nat := 0xffff3300ffff3300
def w202 : Nat := 0x5700570057005700
def w203 : Nat := 0xffffa8a8ffffa8a8
def w204 : Nat := 0xa8a8a8a8a8a8a8a8
def w205 : Nat := 0x22aa22aa22aa22aa
def w206 : Nat := 0x88aa88aa88aa88aa
def w207 : Nat := 0x300030003000300
def w208 : Nat := 0xc0cfcfc0c0cfcfc
def w209 : Nat := 0xafafaaaaafafaaaa
def w210 : Nat := 0xf000ff00f000ff00
def w211 : Nat := 0xfffffc00fffffc00
def w212 : Nat := 0xfc000000fc00
def w213 : Nat := 0xffff0300ffff0300
def w214 : Nat := 0x5d005d005d005d00
def w215 : Nat := 0xffffa2a2ffffa2a2
def w216 : Nat := 0xa2a2a2a2a2a2a2a2
def w217 : Nat := 0xf3000000f300
def w218 : Nat := 0xffff22aaffff22aa
def w219 : Nat := 0xfcf00000fcf0
def w220 : Nat := 0xffff88aaffff88aa
def w221 : Nat := 0xf3f00000f3f0
def w222 : Nat := 0x5050707050507070
def w223 : Nat := 0xaaaaa8a8aaaaa8a8
def w224 : Nat := 0xa0a0a2a2a0a0a2a2
def w225 : Nat := 0xaa22aa00aa22aa
def w226 : Nat := 0xaaaa88aaaaaa88aa
def w227 : Nat := 0xfafaf2f2fafaf2f2
def w228 : Nat := 0xf0003000f000300
def w229 : Nat := 0xee00ee00ee00ee00
def w230 : Nat := 0xbb00bb00bb00bb00
def w231 : Nat := 0xecececececececec
def w232 : Nat := 0xa0a00000a0a
def w233 : Nat := 0x8c8c8c8c8c8c8c8c
def w234 : Nat := 0x88cc88cc88cc88cc
def w235 : Nat := 0xeeeecccceeeecccc
def w236 : Nat := 0x4444cccc4444cccc
def w237 : Nat := 0xfafaf0f0fafaf0f0
def w238 : Nat := 0x5050f0f05050f0f0
def w239 : Nat := 0x5500ff005500ff00
def w240 : Nat := 0xddddccccddddcccc
def w241 : Nat := 0x8888cccc8888cccc
def w242 : Nat := 0xf0f00000f0f00000
def w243 : Nat := 0xf0f00000f0f0000
def w244 : Nat := 0xf3f0f3f0f3f0f3f0
def w245 : Nat := 0x330000003300
def w246 : Nat := 0xf0000000f00
def w247 : Nat := 0xfcfcccccfcfccccc
def w248 : Nat := 0xc0ccccc0c0ccccc
def w249 : Nat := 0xccccfcfcccccfcfc
def w250 : Nat := 0xa0a0aaaaa0a0aaaa
def w251 : Nat := 0xcfcfcccccfcfcccc
def w252 : Nat := 0xc0c0ccccc0c0cccc
def w253 : Nat := 0xffccccccffcccccc
def w254 : Nat := 0xcccccc00cccccc
def w255 : Nat := 0xaaaa0000aaaa0000
def w256 : Nat := 0x5555000055550000
def w257 : Nat := 0xcccc0000cccc0000
def w258 : Nat := 0x3333000033330000
def w259 : Nat := 0xf0f00000f0f0
def w260 : Nat := 0x5555444455554444
def w261 : Nat := 0xffffeeeeffffeeee
def w262 : Nat := 0x5f5f4c4c5f5f4c4c
def w263 : Nat := 0xffa0ffa0ffa0ffa0
def w264 : Nat := 0xafafa0a0afafa0a0
def w265 : Nat := 0xf0a0ffa0f0a0ffa0
def w266 : Nat := 0xffa00000ffa0
def w267 : Nat := 0xffffa0a0ffffa0a0
def w268 : Nat := 0xffffececffffecec
def w269 : Nat := 0xf0f0c0c0f0f0c0c0
def w270 : Nat := 0xffffffccffffffcc
def w271 : Nat := 0xff00cc00ff00cc
def w272 : Nat := 0xffffcc00ffffcc
def w273 : Nat := 0xffffff00ffffff00
def w274 : Nat := 0xffffffa0ffffffa0
def w275 : Nat := 0x5f005f005f005f00
def w276 : Nat := 0xff00a000ff00a0
def w277 : Nat := 0xf00ff000f00ff00
def w278 : Nat := 0xfff0ffc0fff0ffc0
def w279 : Nat := 0x303000003030
def w280 : Nat := 0xaaa0aaa0aaa0aaa0
def w281 : Nat := 0xa0aaa0aaa0aaa0aa
def w282 : Nat := 0xcfcccfcccfcccfcc
def w283 : Nat := 0xfff0ff00fff0ff00
def w284 : Nat := 0xaaaaa0a0aaaaa0a0
def w285 : Nat := 0xccffccccccffcccc
def w286 : Nat := 0xa0ff0000a0ff0000
def w287 : Nat := 0xeca0eca0eca0eca0
def w288 : Nat := 0xffa0a0a0ffa0a0a0
def w289 : Nat := 0x4c004c004c004c00
def w290 : Nat := 0xa0ffa0a0a0ffa0a0
def w291 : Nat := 0xffa00000ffa00000
def w292 : Nat := 0xcc80cc80cc80cc80
def w293 : Nat := 0xffff5f00ffff5f00
def w294 : Nat := 0x5f5f00005f5f0000
def w295 : Nat := 0xffff0000ffff00
def w296 : Nat := 0xeeaacc00eeaacc00
def w297 : Nat := 0x5f5f5f005f5f5f00
def w298 : Nat := 0xa0a0ffa0a0a0ffa0
def w299 : Nat := 0xfff00000fff0000
def w300 : Nat := 0x33ff000033ff0000
def w301 : Nat := 0x55ff000055ff0000
def w302 : Nat := 0xcc44cc44cc44cc44
def w303 : Nat := 0xffff00aaffff00aa
def w304 : Nat := 0xff550000ff550000
def w305 : Nat := 0xfffff000fffff000
def w306 : Nat := 0xcc0ccc0ccc0ccc0c
def w307 : Nat := 0xffff00f0ffff00f0
def w308 : Nat := 0xff0f0000ff0f0000
def w309 : Nat := 0xcccccc00cccccc00
def w310 : Nat := 0xcc00cccccc00cccc
def w311 : Nat := 0xffaaaaaaffaaaaaa
def w312 : Nat := 0x55ff55ff44cc44cc
def w313 : Nat := 0xfaf0aa00faf0aa00
def w314 : Nat := 0xff00ff00cc00cc00
def w315 : Nat := 0xffff000000000000
def w316 : Nat := 0xffffaa00aa00aa00
def w317 : Nat := 0xffffffffcccccccc
def w318 : Nat := 0xaa00ffff8800cccc
def w319 : Nat := 0xffffffff00000000
def w320 : Nat := 0xaf0faa00af0faa00
def w321 : Nat := 0xf000f000f0f0f0f0
def w322 : Nat := 0xffffffffaa00aa00
def w323 : Nat := 0xff00ff00cccccccc
def w324 : Nat := 0xf000f000f030f030
def w325 : Nat := 0xff0fff0fcc0ccc0c
def w326 : Nat := 0xff00ffffcc00cccc
def w327 : Nat := 0xffffffffeecceecc
def w328 : Nat := 0xffffeecceecc
def w329 : Nat := 0xafffafffaa00aa00
def w330 : Nat := 0xffffcccccccc
def w331 : Nat := 0xfafaaaaaf8f88888
def w332 : Nat := 0xff00ff00ee00ee00
def w333 : Nat := 0xff00ff00aa00aa00
def w334 : Nat := 0xaf0f0000af0f0000
def w335 : Nat := 0xfefceeccfefceecc
def w336 : Nat := 0x3230220032302200
def w337 : Nat := 0xcccccccc
def w338 : Nat := 0xfa00aa00fa00aa00
def w339 : Nat := 0xfffffffffaf0aa00
def w340 : Nat := 0xfaf0aa00
def w341 : Nat := 0x50f0000050f00000
def w342 : Nat := 0x50f00000dcfccccc
def w343 : Nat := 0x50f0000050f0000
def w344 : Nat := 0xff00ff0000000000
def w345 : Nat := 0xff00ff00000000
def w346 : Nat := 0x5500550044004400
def w347 : Nat := 0xff00ff00cc00cc
def w348 : Nat := 0xfff0fff00000000
def w349 : Nat := 0xff00ffeecceecc
def w350 : Nat := 0xffff0000
def w351 : Nat := 0xaaffaaffaaccaacc
def w352 : Nat := 0xaaffaaffaa00aa00
def w353 : Nat := 0xfaf00000faf00000
def w354 : Nat := 0xffff0000cccc0000
def w355 : Nat := 0xff000033ff0000
def w356 : Nat := 0x5500550077007700
def w357 : Nat := 0xff00ff00dd00dd00
def w358 : Nat := 0xffffffffeeeeeeee
def w359 : Nat := 0xffffffffaaaaaaaa
def w360 : Nat := 0xaa00ffff00000000
def w361 : Nat := 0xeeccffffcccccccc
def w362 : Nat := 0xffffffffddffcccc
def w363 : Nat := 0x3333333322002200
def w364 : Nat := 0x3333333300000000
def w365 : Nat := 0xdd00dd00cc00cc00
def w366 : Nat := 0xddffddffcccccccc
def w367 : Nat := 0x55ff55ff00000000
def w368 : Nat := 0x33330000
def w369 : Nat := 0xaaaaaaaa88888888
def w370 : Nat := 0x22222222
def w371 : Nat := 0x33003300
def w372 : Nat := 0xffffffff55ff0000
def w373 : Nat := 0xffccffcccccccccc
def w374 : Nat := 0x50505050f0f0f0f0
def w375 : Nat := 0x5050505070707070
def w376 : Nat := 0xff00ff00
def w377 : Nat := 0xeeeeeeeecccccccc
def w378 : Nat := 0x55005500ff00ff00
def w379 : Nat := 0xaaaaaaaa00000000
def w380 : Nat := 0xff00ff0055005500
def w381 : Nat := 0xaaaaaaaa

def s0_T : Nat := 0x6c6c6c6c6c6c6c6c
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x20,0x40]
def s0_QM : List Nat := [0x1,0x2,0x10,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1,w3],[w0,w1],[w4,w2,w1],[w5,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0x0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x7676767676767676
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s1_QM : List Nat := [0x1,0x8,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w6],[w7,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w1,w8],[w5,w2,w1],[w2,w1,w9],[w10,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x5e5e5e5e5e5e5e5e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s2_QM : List Nat := [0x1,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w11],[w12,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w13,w3],[w14,w2,w3],[w2,w3,w9],[w15,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0xb8b8b8b8b8b8b8b8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x10,0x20,0x80]
def s3_QM : List Nat := [0x1,0x2,0x4,0x40]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x5656565656565656
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x10,0x40]
def s4_QM : List Nat := [0x1,0x8,0x20,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w2,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w1,w9],[w2,w3,w9],[w2,w9],[w15,w2,w3],[w10,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0x0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x7878787878787878
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x8,0x10,0x20,0x40]
def s5_QM : List Nat := [0x1,0x2,0x4,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w16,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w16,w2,w3],[w16,w1,w3],[w16,w3],[w17,w2,w3],[w14,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x3636363636363636
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x10,0x20]
def s6_QM : List Nat := [0x1,0x8,0x40,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w1,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w1,w8],[w1,w3,w8],[w1,w8],[w4,w1,w3],[w5,w2,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0x0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x43210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x606060606060606
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x4]
def s7_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w8,w9],[w4,w15]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w1,w3,w8],[w4,w1,w3],[w2,w3,w9],[w15,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1010]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x4e4e4e4e4e4e4e4e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x4,0x8,0x40]
def s8_QM : List Nat := [0x1,0x10,0x20,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x3a3a3a3a3a3a3a3a
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x8,0x10,0x20]
def s9_QM : List Nat := [0x1,0x4,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s10_QM : List Nat := [0x1,0x40,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w1,w18],[w19,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w1,w13,w3],[w17,w1,w3],[w1,w3,w8],[w4,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [0x10]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x3838383838383838
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x8,0x10,0x20]
def s11_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w1,w11],[w20,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w16,w1,w3],[w14,w1,w3],[w1,w3,w8],[w4,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x1a1a1a1a1a1a1a1a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x8,0x10]
def s12_QM : List Nat := [0x1,0x4,0x20,0x40,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w2,w21],[w22,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w2,w13,w3],[w14,w2,w3],[w2,w23,w3],[w10,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xbcbcbcbcbcbcbcbc
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x4,0x8,0x10,0x20,0x80]
def s13_QM : List Nat := [0x1,0x2,0x40]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w24,w1],[w25,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w16,w1,w3],[w14,w1,w3],[w0,w1,w3],[w5,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [0x10]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [0x3210]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x1e1e1e1e1e1e1e1e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x4,0x8,0x10]
def s14_QM : List Nat := [0x1,0x20,0x40,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_1 : List (List Nat) := [[w13,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w2,w13,w3],[w1,w13,w3],[w13,w3],[w17,w1,w3],[w14,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 2 [0x0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 5 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w2,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 5) (nx := s14_x_2) (decHints s14_P 5 [0x43210]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x76fc76fc76fc76fc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,9,10,12,13,14],[0,1,8,11,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s15_QM : List Nat := [0x1,0x2,0x100,0x800,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x4e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x7666766676667666
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,5,6,9,10,12,13,14],[0,3,4,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x20,0x40,0x200,0x400,0x1000,0x2000,0x4000]
def s16_QM : List Nat := [0x1,0x8,0x10,0x80,0x100,0x800,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0xae0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0x7f6c7f6c7f6c7f6c
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,8,9,10,11,12,13,14],[0,1,4,7,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s17_QM : List Nat := [0x1,0x2,0x10,0x80,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x4e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0x5e5a5e5a5e5a5e5a
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,6,9,10,11,12,14],[0,2,5,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x8,0x10,0x40,0x200,0x400,0x800,0x1000,0x4000]
def s18_QM : List Nat := [0x1,0x4,0x20,0x80,0x100,0x2000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0xae0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0xbfa0bfa0bfa0bfa0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,7,8,9,10,11,12,13,15],[0,1,2,3,4,6,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x4000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0x5f6c5f6c5f6c5f6c
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,8,9,10,11,12,14],[0,1,4,7,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x10,0x80,0x2000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x7e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x5076507650765076
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false)]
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
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,4,5,6,12,14],[0,3,7,8,9,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x1000,0x4000]
def s21_QM : List Nat := [0x1,0x8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s21_d_3 : List (List Nat) := [[w27,w2,w1,w3],[w2,w1,w18,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w2,w1,w13,w3,w26],[w17,w2,w1,w3,w26],[w2,w1,w8,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 7 [0x440e1320]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 15 [0x1e11e00e16115325,0x7e0]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 0x6c006c006c006c
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6],[0,1,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x8,0x20,0x40]
def s22_QM : List Nat := [0x1,0x2,0x10,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x8e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0xaf80af80af80af80
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[7,8,9,10,11,13,15],[0,1,2,3,4,5,6,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def s23_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x1000,0x4000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0x40ec40ec40ec40ec
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,14],[0,1,4,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x8,0x20,0x40,0x80,0x4000]
def s24_QM : List Nat := [0x1,0x2,0x10,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xc0eec0eec0eec0ee
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,14,15],[0,4,8,9,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x10,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x5e005e005e005e
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,6],[0,5,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s26_QM : List Nat := [0x1,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0xfea0fea0fea0fea
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,8,9,10,11],[0,2,4,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x800]
def s27_QM : List Nat := [0x1,0x4,0x10,0x1000,0x2000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0x566056605660566
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(0,[(1,1,2)]),(1,[(1,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,5,6,8,10],[0,3,4,7,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x2,0x4,0x20,0x40,0x100,0x400]
def s28_QM : List Nat := [0x1,0x8,0x10,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,2,5,7,1,9,6,8,3,4]]
def s28_d_2 : List (List Nat) := [[w8,w28,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0x2]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 1 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w2,w3,w28,w29],[w2,w30,w3,w26],[w31,w2,w3,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 1) (nx := s28_x_2) (decHints s28_P 3 [0x223]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 3 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w2,w1,w3,w26,w28],[w31,w2,w1,w3,w26],[w2,w3,w26,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 3) (nx := s28_x_3) (decHints s28_P 20 [0x1e25326540174039,0x11626]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 21 [0x1e078380e04001e1,0x42e00e1511]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 0x5576557655765576
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,4,5,6,8,10,12,14],[0,3,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x4000]
def s29_QM : List Nat := [0x1,0x8,0x80,0x200,0x800,0x2000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x8e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0x45ea45ea45ea45ea
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(0,1,2)]),(1,[(2,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,8,10,14],[0,2,4,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x100,0x400,0x4000]
def s30_QM : List Nat := [0x1,0x4,0x10,0x200,0x800,0x1000,0x2000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,2,3,8,9,10,11,1,4,5,6,7,12,13,14]]
def s30_d_1 : List (List Nat) := [[w7,w32],[w33,w22],[w2,w34]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_1 : LevelN true s30_T 1 s30_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1 := toC16 s30_d_1
theorem s30_n_1 : 3 = s30_d_1.length := rfl
def s30_d_2 : List (List Nat) := [[w10,w2,w32],[w2,w33,w23],[w35,w2,w32],[w36,w2,w33]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 3) (nx := s30_x_1) (decHints s30_P 6 [0x545343]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 4 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w2,w1,w3,w32],[w2,w33,w1,w3],[w5,w2,w1,w32],[w5,w2,w33,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 4) (nx := s30_x_2) (decHints s30_P 4 [0x6543]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 4 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w2,w1,w8,w26],[w5,w2,w1,w3,w26],[w5,w2,w1,w26],[w2,w1,w3,w26,w28],[w31,w2,w1,w3,w26],[w2,w1,w37,w3,w26],[w38,w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 4) (nx := s30_x_3) (decHints s30_P 21 [0x81198143700e10e2,0xba22659]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 7 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 24 [0xb2625413120e0700,0x13b12b1e072e01]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0xcfeacfeacfeacfea
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,8,9,10,11,14,15],[0,2,4,12,13])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s31_QM : List Nat := [0x1,0x4,0x10,0x1000,0x2000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,1,0,3]]
def s31_d_3 : List (List Nat) := [[w1,w3,w26,w28],[w10,w2,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 2 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 4 [0x3210]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0x788078807880788
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x8,0x80,0x100,0x200,0x400]
def s32_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x4e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x366036603660366
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(0,[(1,0,2)]),(1,[(1,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,5,6,8,9],[0,3,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x4,0x20,0x40,0x100,0x200]
def s33_QM : List Nat := [0x1,0x8,0x10,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,2,5,4,7,1,8,9,3,6]]
def s33_d_2 : List (List Nat) := [[w9,w28,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0x2]) s33_cfg (LevelN_nil true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 1 = s33_d_2.length := rfl
def s33_d_3 : List (List Nat) := [[w1,w3,w28,w29],[w39,w1,w3,w28],[w40,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 1) (nx := s33_x_2) (decHints s33_P 3 [0x224]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 3 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w1,w3,w26,w28],[w2,w1,w3,w26,w29],[w39,w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 3) (nx := s33_x_3) (decHints s33_P 22 [0x941132332236423,0x650175]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 3 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 3) (nx := s33_x_4) (decHints s33_P 21 [0x5000e14111e01e1,0x52e078680e]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 0x47f847f847f847f8
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(2,[(0,0,2)]),(3,[(2,0,1)]),(0,[(3,0,1)]),(1,[(1,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,5,6,7,8,9,10,14],[0,1,2,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x4000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x800,0x1000,0x2000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 10 10 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,0,2,3,4,5,9,10,6,11,12,13,16,7,14,15],[8,18,17,19,20,21,22,23,24,25]]
def s34_d_2 : List (List Nat) := [[w41,w42,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 1 = s34_d_2.length := rfl
def s34_d_3 : List (List Nat) := [[w16,w42,w43,w26],[w44,w16,w42,w26],[w16,w45,w3,w26],[w16,w46,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 1) (nx := s34_x_2) (decHints s34_P 2 [0x75]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 4 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w16,w42,w3,w26],[w16,w1,w3,w26,w47],[w48,w16,w1,w3,w26],[w15,w14,w3,w26],[w14,w1,w3,w26,w47],[w48,w14,w1,w3,w26],[w49,w2,w1,w3,w26],[w2,w1,w3,w50,w26],[w15,w2,w42,w3,w26],[w2,w42,w1,w43,w26],[w2,w1,w3,w43,w26],[w2,w1,w43,w26],[w44,w2,w42,w1,w26],[w2,w1,w3,w51,w26],[w2,w45,w1,w3,w26],[w2,w46,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 4) (nx := s34_x_3) (decHints s34_P 33 [0xa500559751e833,0x6171662b2b00220b,0xb6a90e]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 16 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w16,w1,w3,w26],[w14,w1,w3,w26],[w15,w2,w1,w3,w26],[w2,w42,w1,w3,w26],[w52,w2,w1,w3,w26],[w2,w1,w3,w26,w47],[w48,w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 16) (nx := s34_x_4) (decHints s34_P 130 [0x51e072e0507e2020,0xe00b1e05e3020a59,0x1123324b5b3b5b2,0x10b02b007b441b1,0x400708323206b11,0xe011bb1bab9b8b1,0x4cb104233204006b,0x632323b90e041e01,0x32114140e1040db1,0x14ba0e14eb001b23,0x114]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 7 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 7) (nx := s34_x_5) (decHints s34_P 26 [0x132321231930072,0x1b14b103b00b1a]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 0xb888b888b888b888
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s35_B s3_B s3_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,7,11,12,13,15],[0,1,2,4,5,6,8,9,10,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x8,0x80,0x800,0x1000,0x2000,0x8000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x4000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0x0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 0xcffacffacffacffa
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s36_B s10_B s10_L (by decide +kernel)
def s36_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,14,15],[0,2,12,13])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s36_QM : List Nat := [0x1,0x4,0x1000,0x2000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 15 12 4 16 18764998447377 281474976710655 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x5e0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 0x376037603760376
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s37_B s14_B s14_L (by decide +kernel)
def s37_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(2,[(1,0,2)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(0,[(1,1,2)]),(1,[(2,0,2)]),(2,[(2,0,2)]),(0,[(3,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,4,5,6,8,9],[0,3,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x100,0x200]
def s37_QM : List Nat := [0x1,0x8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,3,4,8,7,10,9,17,22,14,20,11,15,16],[18,19,21,23,24,25,27,5,26,28,29,43,30,31,32,37],[38,39,41,42,47,6,33,34,35,36,12,40,44,45,46,48],[49,13,50,51,52,53]]
def s37_d_3 : List (List Nat) := [[w27,w1,w3,w28],[w2,w1,w53,w26],[w54,w1,w3,w28],[w55,w2,w9,w26],[w2,w9,w28,w29],[w56,w2,w9,w26],[w3,w9,w28,w29],[w57,w1,w3,w28],[w9,w28,w29],[w56,w9,w26,w28],[w57,w1,w9,w28],[w56,w3,w28,w29],[w58,w1,w26],[w59,w2,w9,w26],[w57,w2,w9,w29],[w60,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 12 [0x545564404254]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 16 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w1,w13,w3,w26,w28],[w2,w1,w3,w61,w26],[w62,w2,w1,w3,w26],[w2,w1,w3,w26,w63],[w27,w2,w1,w3,w26],[w1,w3,w8,w26,w28],[w2,w1,w8,w9,w26],[w55,w2,w1,w3,w26],[w2,w1,w3,w26,w64],[w54,w2,w1,w3,w26],[w2,w1,w9,w26,w28],[w10,w2,w1,w26,w28],[w2,w1,w3,w28,w29],[w56,w2,w1,w3,w26],[w65,w2,w1,w3,w26],[w1,w3,w9,w26,w28],[w1,w9,w26,w28],[w10,w1,w26,w28],[w1,w3,w28,w29],[w1,w3,w26,w28,w63],[w56,w1,w3,w26,w28],[w1,w3,w26,w28,w64],[w65,w1,w3,w26,w28],[w66,w1,w3,w9,w26],[w66,w1,w9,w26],[w66,w10,w1,w26],[w67,w2,w1,w3,w26],[w2,w3,w9,w26,w29],[w2,w1,w9,w26,w47],[w2,w1,w3,w26,w68],[w57,w2,w1,w3,w26],[w2,w1,w9,w61,w26],[w67,w2,w1,w9,w26],[w2,w9,w26,w29],[w2,w1,w9,w26,w68],[w57,w2,w1,w9,w26],[w69,w2,w1,w3,w26],[w70,w2,w1,w3,w26],[w71,w2,w1,w3,w26],[w59,w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 16) (nx := s37_x_3) (decHints s37_P 138 [0xb04b040b13b000b2,0x5b5564b30911292c,0x1b4306b025b386b2,0x78b0e6a76447b044,0x1b688661e464559b,0xb6334400ab0e6a,0x2e52b4034b4ab8b3,0xb40e8db2b8772b86,0xb7b200bb011b2152,0xeb75577a75b5219c,0x3fbeb9b127bb2211,0xbb1]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 40 = s37_d_4.length := by decide +kernel
def s37_d_5 : List (List Nat) := [[w2,w1,w13,w3,w26],[w2,w1,w3,w8,w26],[w2,w1,w3,w26,w28],[w1,w3,w26,w28],[w66,w1,w3,w26],[w2,w1,w3,w9,w26],[w2,w1,w9,w26],[w10,w2,w1,w26],[w2,w1,w3,w26,w29],[w2,w1,w3,w26,w47]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 40) (nx := s37_x_4) (decHints s37_P 223 [0x3b1223230b0e2322,0xe1311cb305b9014b,0x1317b23b211b36b0,0x36b3630b308ba0ac,0xdbab9b0e0303004,0xb430eb1a140bb292,0xc60e03c002c461cf,0xec4dc4041e0cc6b,0xbfc5c4c2b0308e30,0x3b3151b1525e06c2,0x27c2e12114cfb0d3,0x1e201d0c0718c121,0x5c51c9b53d52d525,0x5d4d70e29c220e17,0x2cab81e21e125e17,0x3003c0db1e26d6c8,0xe0200229c7c27d39,0x9d3a300208d10c10,0x11e0100ad20c218c]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 10 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 10) (nx := s37_x_5) (decHints s37_P 28 [0xb394b0133b1230b2,0x2a07b121b6b105,0x18b]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 0x8fa08fa08fa08fa0
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s38_B s11_B s11_L (by decide +kernel)
def s38_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[5,7,8,9,10,11,15],[0,1,2,3,4,6,12,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x20,0x80,0x100,0x200,0x400,0x800,0x8000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x1000,0x2000,0x4000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x5e0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 0x3ec03ec03ec03ec
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s39_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s39_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s39_B s14_B s14_L (by decide +kernel)
def s39_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,1,2)]),(2,[(1,0,1)]),(1,[(3,1,2)])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x4,0x8,0x20,0x40,0x80,0x100,0x200]
def s39_QM : List Nat := [0x1,0x2,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s39_d_2 : List (List Nat) := [[w0,w72,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_2 : LevelN true s39_T 2 s39_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0x4]) s39_cfg (LevelN_nil true s39_T 1) rfl rfl (by decide +kernel)
def s39_x_2 := toC16 s39_d_2
theorem s39_n_2 : 1 = s39_d_2.length := rfl
def s39_d_3 : List (List Nat) := [[w2,w3,w72,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 1) (nx := s39_x_2) (decHints s39_P 1 [0x3]) s39_cfg s39_l_2 s39_n_2 rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 1 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w2,w1,w37,w3,w26],[w2,w1,w3,w26,w47],[w38,w2,w1,w3,w26],[w48,w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 1) (nx := s39_x_3) (decHints s39_P 12 [0x612212103512]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 4 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w2,w1,w3,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 4) (nx := s39_x_4) (decHints s39_P 16 [0x7e00e121122e13e0,0x9873]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T : Nat := 0x76fc66cc76fc66cc
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s40_B s15_B s15_L (by decide +kernel)
def s40_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,3,6,7,9,10,13,14,18,19,20,21,22,23,25,26,28,29,30],[0,1,4,5,8,11,12,15,16,17,24,27,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s40_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x800,0x1000,0x8000,0x10000,0x20000,0x1000000,0x8000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0xbe0]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x500076fc500076fc
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s41_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s41_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s41_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s41_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s41_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s41_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true) := mkSlice (w := 4) s41_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],true) := mkSlice (w := 6) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (0x3300330033003300,3,[0,2,4],false) := mkSlice (w := 8) s41_B s8_B s8_L (by decide +kernel)
def s41_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],true),(0xff000000ff00,4,[0,1,2],false),(0xf000f000f000f00,4,[0,1,4],false),(0xf0f00000f0f,4,[0,1,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],true),(0x3300330033003300,3,[0,2,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(0,[(2,0,1)]),(12,[(1,0,1)]),(9,[(1,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(12,[(1,1,2)]),(11,[(1,0,2)]),(11,[(2,0,2)]),(11,[(2,1,2)]),(8,[(1,0,2)]),(11,[(1,1,2)]),(11,[(1,1,2),(1,0,2)]),(10,[(0,0,2)]),(8,[(3,0,2)]),(9,[(2,1,2)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(10,[(3,0,2)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,3,4,5,6,7,9,10,12,13,14,28,30],[0,1,8,11,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000,0x10000000,0x40000000]
def s41_QM : List Nat := [0x1,0x2,0x100,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 33 33 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[8,1,3,2,4,0,9,6,5,10,12,7,11,14,13,27],[16,20,22,17,19,24,15,30,18,33,36,50,40,51,56,38],[42,52,53,57,58,37,41,43,44,45,46,49,54,55,63,66],[34,47,48,73,78,89,131,142,153,39,61,91,102,136,170,187],[193,35,29,59,60,62,67,69,75,76,81,82,95,96,98,104],[105,116,117,118,124,150,151,168,172,180,190,194,23,21,64,68],[72,74,83,92,94,97,109,110,115,119,120,123,129,130,132,133],[135,140,143,144,157,162,163,164,167,169,171,173,176,178,179,183],[188,189,197,200,203,208,209,210,26,25,71,77,80,84,85,86],[88,90,100,103,106,107,111,112,113,114,121,122,125,128,134,137],[146,147,148,149,152,154,155,160,161,165,174,175,177,181,182,184],[191,195,198,199,204,207,211,220,248,278,28,65,70,79,87,93],[99,101,126,138,139,145,156,158,159,166,186,192,196,201,202,212],[217,218,221,241,272,304,317,108,127,141,185,205,206,214,219,222],[223,224,225,226,227,230,236,237,238,246,270,271,274,276,277,311],[315,323,334,348,350,353,354,383,213,215,216,228,229,231,232,233],[234,239,240,242,244,245,249,250,251,256,257]]
def s41_d_3 : List (List Nat) := [[w74,w75,w76,w73],[w2,w76,w26,w77],[w17,w78,w26,w73],[w79,w1,w80,w73],[w2,w80,w9,w81],[w82,w3,w83,w84],[w78,w85,w26,w73],[w86,w74,w76,w73],[w78,w2,w87,w73],[w74,w37,w9,w88],[w89,w74,w1,w37],[w90,w91,w1,w3],[w90,w74,w1,w92],[w91,w1,w93,w73],[w74,w1,w94,w73],[w95,w79,w37,w73],[w95,w78,w26,w73],[w89,w74,w1,w80],[w96,w97,w98,w73],[w74,w99,w87,w73],[w100,w101,w74,w80],[w102,w98,w83,w84],[w103,w74,w87,w73],[w104,w103,w74,w73],[w96,w3,w98,w83],[w105,w74,w3,w98],[w78,w106,w26,w73],[w78,w74,w87,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [0x7b]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 28 = s41_d_3.length := rfl
def s41_d_4_0 : List (List Nat) := [[w74,w1,w3,w107,w73],[w74,w108,w26,w73,w84],[w74,w1,w107,w108,w73],[w109,w74,w3,w9,w73],[w109,w74,w3,w73,w84],[w74,w1,w3,w110,w73],[w105,w2,w3,w26,w111],[w74,w1,w3,w112,w73],[w100,w113,w2,w3,w26],[w31,w1,w93,w26,w73],[w100,w2,w93,w26,w73],[w74,w75,w3,w9,w73],[w15,w74,w75,w3,w73],[w74,w75,w3,w73,w84],[w100,w74,w75,w3,w73],[w2,w75,w76,w26,w73],[w100,w2,w3,w26,w77],[w74,w3,w26,w114,w84],[w74,w1,w3,w115,w73],[w2,w3,w26,w116,w114],[w17,w79,w3,w26,w73],[w17,w74,w76,w26,w73],[w79,w1,w8,w26,w73],[w74,w1,w80,w9,w73],[w2,w42,w80,w9,w73],[w2,w117,w80,w9,w73],[w118,w2,w1,w80,w73],[w2,w1,w3,w80,w81],[w119,w31,w1,w97,w73],[w2,w97,w26,w83,w84],[w74,w1,w97,w120,w73],[w100,w101,w2,w3,w26],[w2,w1,w121,w26,w73],[w100,w2,w99,w26,w73],[w100,w2,w121,w26,w73],[w100,w101,w2,w97,w26],[w102,w2,w26,w83,w84],[w103,w74,w2,w26,w73],[w122,w3,w26,w83,w84],[w2,w3,w98,w83,w84],[w123,w2,w3,w26,w84],[w74,w124,w26,w73,w84],[w82,w74,w3,w73,w84],[w74,w3,w125,w73,w84],[w78,w2,w1,w26,w73],[w106,w2,w76,w26,w73],[w100,w2,w126,w26,w73],[w74,w85,w76,w26,w73],[w100,w86,w74,w3,w73],[w74,w2,w76,w87,w73],[w100,w78,w2,w26,w73],[w100,w2,w127,w26,w73],[w74,w1,w37,w128,w73],[w74,w128,w26,w73,w84],[w74,w1,w107,w128,w73],[w74,w1,w128,w129,w73],[w74,w3,w26,w88,w84],[w74,w1,w3,w129,w88],[w74,w3,w9,w26,w88],[w74,w1,w37,w3,w88],[w74,w1,w3,w110,w88],[w130,w74,w37,w9,w73],[w90,w74,w3,w26,w84],[w74,w131,w3,w98,w73],[w74,w131,w3,w87,w73],[w74,w1,w37,w132,w73],[w89,w74,w1,w3,w26],[w74,w1,w133,w26,w73],[w90,w134,w74,w1,w3],[w74,w1,w37,w93,w73],[w38,w74,w1,w93,w73],[w74,w93,w26,w73,w84],[w100,w74,w93,w26,w73],[w74,w1,w112,w93,w73],[w74,w1,w93,w129,w73],[w134,w74,w1,w93,w73],[w74,w3,w26,w135,w84],[w74,w1,w3,w129,w135],[w95,w79,w3,w26,w73],[w95,w74,w37,w9,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4_0 : LevelN true s41_T 4 s41_d_4_0 := levelStep_fast (nl := 28) (nx := s41_x_3) (decHints s41_P 46 [0xfb60feb5d5debeb6,0xf0e6b1b6bac6acfb,0xd960f4ca4c4b7bd4,0xc7bbced9bc01c1ce,0xfcecdccccc5c65c5,0x7d67d6d]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_d_4_1 : List (List Nat) := [[w95,w74,w76,w26,w73],[w74,w1,w37,w136,w73],[w119,w74,w3,w98,w73],[w79,w1,w97,w26,w73],[w74,w1,w97,w137,w73],[w138,w1,w97,w26,w73],[w74,w1,w50,w97,w73],[w139,w74,w1,w37,w73],[w100,w101,w74,w3,w26],[w140,w74,w1,w97,w73],[w74,w97,w26,w83,w84],[w74,w1,w97,w129,w83],[w74,w1,w80,w132,w73],[w74,w1,w97,w141,w73],[w89,w74,w1,w97,w26],[w74,w1,w97,w142,w73],[w139,w74,w1,w80,w73],[w96,w1,w97,w26,w73],[w100,w74,w97,w26,w84],[w74,w1,w97,w98,w73],[w143,w97,w26,w73,w84],[w96,w97,w26,w73,w84],[w74,w80,w97,w73,w84],[w74,w97,w98,w73,w84],[w74,w1,w99,w26,w73],[w74,w1,w121,w26,w73],[w74,w1,w97,w87,w73],[w100,w74,w99,w26,w73],[w100,w74,w121,w26,w73],[w100,w74,w97,w87,w73],[w100,w74,w80,w97,w73],[w100,w101,w74,w97,w26],[w74,w1,w80,w73,w144],[w101,w74,w1,w80,w73],[w74,w1,w97,w145,w73],[w146,w74,w1,w97,w73],[w74,w3,w26,w147,w84],[w102,w74,w26,w83,w84],[w102,w1,w26,w83,w84],[w102,w26,w83,w84],[w100,w102,w74,w26,w84],[w102,w74,w1,w98,w73],[w102,w74,w98,w73,w84],[w103,w74,w1,w26,w73],[w102,w74,w1,w87,w73],[w100,w103,w74,w26,w73],[w103,w74,w26,w73],[w100,w102,w74,w87,w73],[w74,w1,w3,w98,w83],[w143,w3,w26,w83,w84],[w96,w3,w26,w83,w84],[w74,w3,w120,w83,w84],[w74,w3,w98,w83,w84],[w148,w74,w1,w3,w83],[w74,w1,w149,w150,w73],[w79,w74,w1,w37,w73],[w74,w3,w137,w73,w84],[w105,w74,w3,w26,w84],[w74,w3,w9,w98,w73],[w74,w3,w9,w87,w73],[w100,w74,w3,w137,w73],[w74,w1,w3,w151,w73],[w74,w1,w3,w152,w73],[w74,w3,w50,w73,w84],[w74,w1,w3,w153,w73],[w15,w74,w3,w98,w73],[w74,w123,w3,w26,w84],[w100,w74,w3,w98,w84],[w74,w1,w154,w3,w73],[w74,w155,w26,w73,w84],[w143,w3,w26,w73,w156],[w74,w3,w98,w73,w156],[w74,w157,w26,w73,w84],[w96,w74,w3,w98,w73],[w74,w3,w98,w73,w158],[w74,w3,w151,w73,w84],[w74,w154,w3,w73,w84],[w159,w74,w3,w98,w73],[w74,w1,w160,w3,w73],[w78,w74,w1,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4_1 : LevelN true s41_T 4 s41_d_4_1 := levelStep_fast (nl := 28) (nx := s41_x_3) (decHints s41_P 67 [0xfb6b0e4bfb0deb4b,0x6c6c2c6b8b2c0c0c,0xf1b7c64b7c4b7c7b,0xf7f1d1e4b0ed4f12,0x7b7b70f3c2d70f1d,0x4b8ca4c4b2d1e4b,0x4bfb7d612f8ca1d0,0xd009c8c2c0069c9c,0x0]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_d_4_2 : List (List Nat) := [[w74,w1,w160,w76,w73],[w74,w123,w3,w87,w73],[w106,w74,w76,w26,w73],[w100,w74,w126,w26,w73],[w74,w3,w76,w87,w73],[w100,w74,w160,w3,w73],[w74,w76,w87,w73],[w100,w78,w74,w26,w73],[w100,w74,w160,w76,w73],[w100,w74,w127,w26,w73],[w105,w31,w3,w26,w84],[w105,w161,w31,w1,w3],[w2,w1,w3,w120,w88],[w2,w1,w162,w120,w73],[w105,w2,w3,w26,w163],[w105,w122,w2,w3,w26],[w105,w2,w3,w98,w26],[w86,w2,w76,w26,w73],[w164,w85,w76,w26,w73],[w2,w160,w76,w87,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4_2 : LevelN true s41_T 4 s41_d_4_2 := levelStep_fast (nl := 28) (nx := s41_x_3) (decHints s41_P 21 [0xf6c07b80f1c4b6c,0xb7b90f80f4b2b7b9,0x1c5d3b9c3b27]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_d_4 : List (List Nat) := ((s41_d_4_0 ++ s41_d_4_1) ++ s41_d_4_2)
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := (LevelN_append (LevelN_append s41_l_4_0 s41_l_4_1) s41_l_4_2)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 180 = s41_d_4.length := by decide +kernel
def s41_d_5_0 : List (List Nat) := [[w74,w1,w3,w108,w26,w73],[w2,w1,w3,w107,w26,w73],[w165,w2,w1,w3,w26,w73],[w74,w1,w108,w26,w73],[w31,w1,w108,w26,w73],[w2,w108,w26,w73,w84],[w2,w1,w107,w108,w26,w73],[w165,w2,w1,w108,w26,w73],[w161,w2,w1,w108,w26,w73],[w166,w2,w1,w3,w26,w73],[w109,w74,w1,w3,w73],[w109,w2,w3,w9,w26,w73],[w109,w2,w3,w26,w73,w84],[w161,w109,w2,w1,w3,w73],[w74,w1,w3,w26,w73,w111],[w2,w3,w9,w26,w73,w111],[w2,w1,w3,w110,w26,w73],[w16,w74,w3,w9,w26,w73],[w16,w74,w3,w26,w73,w84],[w48,w16,w2,w9,w26,w73],[w16,w2,w3,w26,w73,w158],[w105,w16,w2,w3,w26,w73],[w159,w16,w2,w3,w26,w73],[w74,w1,w13,w97,w26,w73],[w74,w1,w3,w18,w26,w73],[w100,w2,w3,w18,w26,w73],[w2,w1,w3,w112,w26,w73],[w113,w2,w1,w3,w26,w73],[w2,w1,w3,w167,w26,w73],[w2,w1,w3,w26,w73,w168],[w100,w169,w2,w3,w26,w73],[w2,w1,w93,w26,w73],[w2,w1,w3,w26,w73,w135],[w100,w95,w2,w3,w26,w73],[w74,w1,w75,w3,w73],[w2,w75,w3,w9,w26,w73],[w15,w2,w75,w3,w26,w73],[w2,w75,w3,w26,w73,w84],[w100,w2,w75,w3,w26,w73],[w2,w1,w3,w26,w73,w77],[w170,w2,w1,w3,w26,w73],[w161,w2,w1,w75,w3,w73],[w74,w1,w3,w26,w73,w114],[w2,w3,w9,w26,w73,w114],[w15,w2,w3,w26,w73,w114],[w2,w3,w26,w114,w84],[w2,w1,w3,w115,w26,w73],[w2,w1,w3,w125,w26,w73],[w17,w74,w3,w9,w26,w73],[w15,w17,w74,w3,w26,w73],[w17,w74,w3,w26,w73,w84],[w100,w17,w74,w3,w26,w73],[w105,w17,w2,w3,w26,w73],[w17,w2,w3,w26,w73,w116],[w17,w2,w76,w26,w73],[w14,w74,w1,w97,w26,w73],[w74,w1,w8,w9,w26,w73],[w55,w74,w1,w3,w26,w73],[w74,w1,w3,w80,w73],[w2,w42,w8,w9,w26,w73],[w2,w1,w80,w9,w26,w73],[w2,w1,w80,w9,w73],[w2,w1,w171,w3,w26,w73],[w172,w2,w1,w3,w26,w73],[w2,w42,w1,w3,w80,w73],[w2,w117,w1,w3,w80,w73],[w173,w2,w1,w3,w80,w73],[w2,w1,w80,w97,w73],[w2,w1,w3,w26,w73,w147],[w100,w174,w2,w3,w26,w73],[w2,w1,w3,w175,w26,w73],[w4,w74,w3,w26,w73,w84],[w100,w4,w74,w3,w26,w73],[w100,w176,w2,w3,w26,w73],[w100,w4,w2,w76,w26,w73],[w2,w177,w1,w9,w26,w73],[w102,w2,w1,w131,w26,w73],[w31,w74,w1,w131,w3,w73],[w100,w2,w131,w3,w26,w73],[w90,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_0 : LevelN true s41_T 5 s41_d_5_0 := levelStep_fast (nl := 180) (nx := s41_x_4) (decHints s41_P 244 [0x5d1b0e722eb5eb1b,0xb5b772b5b2b60f2b,0x5b60f225b5d5b2b2,0xbac2bfb1e7006655,0xd54c02b51ac0fb32,0xc8b5d81bfb6214ce,0x81cbc51c9ed9296a,0x3b18cc85c71875bc,0xdfcecdc7755779cc,0x7dfc0ec3bdc00666,0x52c00c510d50d6d0,0x7512c1188a0c6c93,0xd40cfc2ec1b7cdc4,0xd3b99226c8296d21,0x3c72d5b1d0e3b5b7,0x9b5aa63c440e69b6,0x3b8c1b3c8c006a65,0x3b9c0b0b63c1b1b6,0x5b0b80f0b5b3b0b6,0x9ca90f60b8c460b5,0x3b3b0e0b69b60b64,0x756b3b6b0b0b66b,0xe7327b7b0022f0,0x830b1]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_1 : List (List Nat) := [[w119,w2,w1,w97,w26,w73],[w119,w102,w2,w1,w26,w73],[w119,w31,w74,w1,w3,w73],[w2,w1,w97,w26,w73,w83],[w31,w74,w1,w97,w73],[w74,w1,w97,w26,w73,w178],[w74,w2,w97,w26,w73,w84],[w100,w74,w2,w97,w26,w73],[w74,w2,w1,w80,w97,w73],[w100,w2,w3,w97,w26,w73],[w101,w2,w1,w3,w26,w73],[w2,w97,w26,w73,w84],[w100,w2,w1,w97,w26,w73],[w100,w2,w97,w26,w73],[w101,w2,w1,w97,w26,w73],[w102,w2,w1,w26,w73,w83],[w102,w74,w2,w26,w73,w84],[w100,w102,w74,w2,w26,w73],[w74,w2,w3,w26,w83,w84],[w2,w1,w3,w26,w83,w84],[w2,w3,w26,w83,w84],[w2,w1,w150,w26,w73],[w179,w74,w1,w3,w26,w73],[w74,w1,w3,w120,w73],[w79,w2,w1,w3,w26,w73],[w74,w2,w1,w3,w137,w73],[w2,w138,w1,w3,w26,w73],[w74,w2,w1,w3,w50,w73],[w96,w2,w1,w3,w26,w73],[w100,w74,w2,w3,w26,w84],[w74,w2,w1,w3,w98,w73],[w143,w2,w3,w26,w73,w84],[w96,w2,w3,w26,w73,w84],[w74,w122,w3,w26,w73,w84],[w180,w74,w3,w26,w73,w84],[w74,w2,w3,w98,w73,w84],[w123,w2,w1,w3,w26,w73],[w74,w2,w1,w76,w26,w73],[w74,w2,w1,w3,w87,w73],[w100,w123,w2,w3,w26,w73],[w100,w106,w2,w3,w26,w73],[w100,w74,w85,w3,w26,w73],[w100,w74,w2,w76,w26,w73],[w100,w74,w2,w181,w26,w73],[w100,w74,w2,w3,w87,w73],[w74,w1,w3,w128,w26,w73],[w74,w1,w128,w26,w73],[w74,w1,w3,w26,w73,w88],[w74,w1,w3,w26,w88],[w130,w74,w3,w9,w26,w73],[w130,w74,w3,w26,w73,w84],[w130,w74,w1,w37,w3,w73],[w130,w74,w1,w3,w129,w73],[w74,w1,w131,w97,w26,w73],[w102,w74,w1,w131,w26,w73],[w74,w131,w3,w26,w73,w84],[w100,w74,w131,w3,w26,w73],[w74,w1,w3,w132,w26,w73],[w182,w74,w1,w3,w26,w73],[w74,w1,w3,w26,w73,w156],[w90,w74,w1,w3,w26,w73],[w74,w1,w131,w37,w3,w73],[w74,w1,w131,w3,w129,w73],[w74,w1,w3,w93,w26,w73],[w74,w1,w93,w26,w73],[w74,w1,w3,w26,w73,w135],[w95,w74,w3,w9,w26,w73],[w15,w95,w74,w3,w26,w73],[w95,w74,w3,w26,w73,w84],[w100,w95,w74,w3,w26,w73],[w95,w74,w1,w37,w3,w73],[w95,w74,w1,w3,w129,w73],[w74,w1,w3,w136,w26,w73],[w74,w1,w3,w26,w73,w183],[w119,w74,w1,w97,w26,w73],[w119,w102,w74,w1,w26,w73],[w119,w74,w3,w26,w73,w84],[w119,w74,w1,w37,w3,w73],[w119,w74,w1,w3,w129,w73],[w74,w1,w97,w9,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_1 : LevelN true s41_T 5 s41_d_5_1 := levelStep_fast (nl := 180) (nx := s41_x_4) (decHints s41_P 356 [0x61ba0f76bfd77fd7,0x76b67fd76b1b9b67,0x6b6ba0f963d96b6b,0x732f1a7b06b666b9,0xe3b6bab3b3b32f6b,0xf4d3b08f0b3b6b3,0xb6b6bab6bab3b3bb,0xe4f6b42f6b42f6b7,0x2f9c0f3b1bc0f977,0x1ac0fa0f7b6b18f2,0x4f00a0a00a4b22aa,0xb722052f0a0d4faf,0x3d1b0b0b6b3b6b70,0x330e5661e0440e1b,0x542332b5440b2d7c,0x93b443b8a93b28d1,0xb62f8f4f3b821012,0x2f83b0ce0f00d0f8,0xb3b28d2b30b15a85,0x8d2b425b1d2b05f0,0xf215f928f9d94d0,0x2f4d01f15f2b9d2f,0x5fa201f7b925f5b7,0x2b45f2b0e75eb2b3,0xf02bad2b55f2b38f,0xb00f2b2e754c2b65,0x62b48f2b82f2bad2,0xdac8b45f92f00ffb,0x92f082f635f6eb0a,0x11f77065f04c655f,0x58f05431fa2f21f7,0xf11fa5675f0541b5,0x751c85f10f631f68,0x85f95f51f41f5c0e,0x52cc2f0b2fc9fa5f,0xb41fec6c5fb5fdc6,0x4b51fd5f00b2ffc8,0x6a5fc5f610f61c6d,0x2b51be5f0c2f02c,0x1f6e5fd2f2b7fd5a,0x671f3c76]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_2 : List (List Nat) := [[w15,w74,w1,w97,w26,w73],[w139,w74,w1,w3,w26,w73],[w74,w3,w97,w26,w73,w84],[w100,w74,w3,w97,w26,w73],[w74,w1,w37,w97,w73],[w74,w1,w97,w26,w73,w184],[w74,w1,w3,w80,w97,w73],[w74,w1,w3,w26,w73,w144],[w101,w74,w1,w3,w26,w73],[w74,w1,w97,w26,w73,w83],[w74,w185,w1,w97,w26,w73],[w74,w1,w97,w132,w26,w73],[w186,w74,w1,w97,w26,w73],[w139,w74,w1,w97,w26,w73],[w74,w1,w97,w26,w73,w84],[w74,w97,w26,w73,w84],[w100,w74,w1,w97,w26,w73],[w100,w74,w97,w26,w73],[w74,w1,w80,w97,w73],[w74,w1,w97,w26,w73,w144],[w101,w74,w1,w97,w26,w73],[w74,w1,w97,w129,w73],[w74,w1,w187,w3,w26,w73],[w74,w1,w3,w26,w73,w147],[w174,w74,w3,w26,w73,w84],[w100,w174,w74,w3,w26,w73],[w102,w74,w1,w26,w73,w83],[w102,w1,w26,w73,w83],[w188,w102,w1,w26,w73],[w102,w74,w1,w26,w73,w84],[w102,w74,w26,w73,w84],[w100,w102,w74,w1,w26,w73],[w100,w102,w74,w26,w73],[w74,w1,w3,w26,w83,w84],[w74,w3,w26,w83,w84],[w189,w74,w1,w3,w26,w73],[w190,w74,w1,w3,w26,w73],[w74,w1,w3,w129,w83],[w74,w1,w3,w120,w73,w83],[w74,w1,w191,w3,w26,w73],[w74,w1,w3,w150,w26,w73],[w74,w1,w150,w26,w73],[w79,w74,w1,w3,w26,w73],[w74,w3,w9,w26,w73,w84],[w100,w74,w3,w9,w26,w73],[w74,w1,w37,w9,w73],[w74,w1,w3,w137,w9,w73],[w74,w1,w3,w137,w73],[w74,w1,w3,w26,w73,w158],[w105,w74,w1,w3,w26,w73],[w74,w138,w1,w3,w26,w73],[w74,w1,w3,w50,w73],[w74,w1,w3,w26,w73,w116],[w15,w74,w3,w26,w73,w84],[w96,w74,w1,w3,w26,w73],[w100,w74,w3,w26,w84],[w159,w74,w1,w3,w26,w73],[w74,w1,w3,w98,w73,w84],[w74,w1,w3,w98,w73],[w143,w74,w3,w26,w73,w84],[w74,w3,w26,w73,w84,w156],[w192,w74,w3,w26,w73,w84],[w96,w74,w3,w26,w73,w84],[w74,w3,w26,w73,w84,w158],[w159,w74,w3,w26,w73,w84],[w74,w3,w98,w73,w84],[w74,w123,w1,w3,w26,w73],[w74,w1,w3,w76,w26,w73],[w74,w1,w76,w26,w73],[w74,w1,w3,w87,w73],[w100,w74,w123,w3,w26,w73],[w100,w106,w74,w3,w26,w73],[w100,w74,w3,w76,w26,w73],[w100,w74,w76,w26,w73],[w100,w74,w181,w26,w73],[w100,w74,w3,w87,w73],[w31,w1,w193,w26,w73],[w31,w3,w9,w26,w73,w84],[w100,w31,w3,w9,w26,w73],[w31,w1,w3,w26,w73,w158]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_2 : LevelN true s41_T 5 s41_d_5_2 := levelStep_fast (nl := 180) (nx := s41_x_4) (decHints s41_P 566 [0x4b8bf2f7e2f6781f,0xf5f00aab4b4b0aab,0x64b4bf2f31f0e69b,0xe64b7a0e4b6b606f,0xf5f4ba57544b4b52,0xf63d91f03f6b4b4b,0x1fd9fab678f16f61,0x3fbd23f713f26f68,0xfab03f6b6b8b8b63,0xf6b6bab53f36f43,0x8f688f46fbdabab2,0xbbdcdabe9f63fbd9,0xabab73f6b6b4b4ba,0x13f16f2e66b6b83f,0xfa8f6b6b6673f53f,0x6b6666fa8f4b4b56,0x1f1b3d6656f83f4b,0xb4b86f6676f3e6b9,0xf7bab086f22fab51,0xf4b4b61b4ba1f7e4,0x6f4bb1f1e4be4fe4,0x1b4b1b4bf7f1e4b9,0x4b7f7f74b0e74b1b,0xdb1f1e4b12f12f0e,0x22f1e8bab8b6a6fd,0x8b0e4b96f4ba1f8b,0x3f66b8fdd4b8bb6f,0xf4b4bd8f4bc8fdd9,0xe7bab4b8bddc6ff7,0xb7d6f2bab1f1e4b1,0xa0a96f4ba1f03f4,0x6f0c3f04bb3fa3f0,0x4b91f1b502bad0e,0x4b50c3f004be8f2e,0xb6b74b0e75aab4b7,0x54766b6babd3faba,0xf0e3f4bc1f61fb5f,0x4f4bd1f6f3f030,0x6c1f31f63cc5f92f,0x4b4b5b62b64b4b1e,0x5504fe3f44671f56,0xf07f52b05f6f4b00,0xf457681f2b4b4b30,0x552b14f62b446e2,0x24f14f0517f02b0,0x2b00e2b34f23f54,0x500e1f04b0addbd0,0x33fd2f21f5e1f27f,0x24ff3f0d6f44a6f,0xadd0f8b37f55661e,0x47f44f44fa3f43f0,0xb2fe0f8bf9f11f0a,0x4bf8fb3f36f2b00a,0x1f64f030f054f40f,0x47f0e6faab6f20ff,0x2e0f1f40f8b8bf8f,0xb34f45646f02be1f,0xfd5f2b557f2b4b04,0xb2b4b2b2b5b09f46,0x2f2b5b2b50f2bcb2,0x2bd1f4493f98f2ba,0xf34f02f2b55661e0,0xf4b19f67fa04b63,0x2b077f2b4b74f4bf,0x2b87f1e2b4b2b67f,0xb29f2b5b84f63fcb,0xf8b0e2b4b2b2b5b2,0x2b4b2b7b2b7b4b39,0xb2b87f74f2b2b02f,0xb7baac6fcd02b002,0xb2b2b5b0e2b1b002,0x6094f5]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_3 : List (List Nat) := [[w105,w31,w1,w3,w26,w73],[w161,w31,w1,w3,w9,w73],[w31,w1,w3,w26,w73,w116],[w15,w31,w3,w26,w73,w84],[w161,w15,w31,w1,w3,w73],[w100,w31,w3,w26,w84],[w159,w31,w1,w3,w26,w73],[w31,w3,w26,w73,w84,w158],[w159,w31,w3,w26,w73,w84],[w31,w1,w3,w76,w26,w73],[w31,w1,w76,w26,w73],[w100,w31,w3,w76,w26,w73],[w100,w31,w76,w26,w73],[w100,w31,w181,w26,w73],[w2,w1,w3,w26,w178,w163],[w194,w2,w1,w3,w26,w73],[w2,w42,w1,w3,w120,w73],[w39,w2,w1,w3,w120,w73],[w2,w195,w1,w3,w26,w73],[w2,w196,w1,w3,w120,w73],[w2,w1,w3,w120,w197,w73],[w198,w2,w1,w3,w120,w73],[w199,w2,w1,w3,w120,w73],[w200,w105,w2,w1,w3,w26],[w200,w2,w1,w3,w26,w201],[w202,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w203],[w204,w2,w3,w26,w73,w84],[w100,w204,w2,w3,w26,w73],[w205,w2,w3,w9,w26,w73],[w2,w3,w9,w26,w73,w163],[w2,w42,w3,w26,w73,w158],[w105,w2,w42,w3,w26,w73],[w206,w2,w3,w9,w26,w73],[w2,w3,w9,w26,w73,w201],[w105,w39,w2,w3,w26,w73],[w122,w2,w3,w9,w26,w73],[w2,w3,w137,w26,w73,w84],[w105,w2,w3,w26,w84],[w2,w3,w9,w98,w26,w73],[w85,w2,w3,w9,w26,w73],[w2,w3,w9,w87,w26,w73],[w100,w48,w2,w9,w26,w73],[w100,w2,w3,w137,w26,w73],[w100,w207,w2,w3,w26,w73],[w105,w48,w2,w1,w26,w73],[w208,w2,w1,w9,w26,w73],[w209,w1,w9,w26,w73],[w2,w1,w210,w9,w73],[w2,w1,w3,w26,w73,w211],[w212,w2,w1,w3,w26,w73],[w161,w2,w1,w3,w137,w73],[w2,w1,w3,w26,w73,w213],[w2,w1,w3,w151,w26,w73],[w105,w2,w1,w76,w26,w73],[w2,w1,w3,w152,w26,w73],[w105,w161,w2,w1,w3,w26],[w214,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w215],[w216,w2,w3,w26,w73,w84],[w2,w3,w50,w26,w73,w84],[w217,w2,w1,w3,w26,w73],[w161,w2,w1,w3,w50,w73],[w39,w2,w3,w26,w73,w116],[w2,w1,w3,w153,w26,w73],[w15,w122,w2,w3,w26,w73],[w15,w2,w3,w98,w26,w73],[w2,w1,w3,w26,w73,w218],[w205,w2,w3,w26,w73,w84],[w219,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w163,w184],[w159,w2,w42,w3,w26,w73],[w2,w1,w3,w26,w73,w220],[w206,w2,w3,w26,w73,w84],[w221,w2,w1,w3,w26,w73],[w2,w3,w26,w201,w84],[w39,w2,w76,w26,w73],[w100,w122,w2,w3,w26,w84],[w2,w1,w124,w26,w73],[w82,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_3 : LevelN true s41_T 5 s41_d_5_3 := levelStep_fast (nl := 180) (nx := s41_x_4) (decHints s41_P 205 [0x2b97f097f94f2b0,0x7b94f0aa0a002b2b,0xb2b5b5b2b5b2b5b0,0xb7b5b2b2b5b2b2b7,0xb5b5b0e2b7b2b2b5,0xb2b7b2b5b2b5b5b2,0xf2b7b2b7b7b2b7b8,0x44000af20452f10d,0xcb227549841b1af0,0x3b3820033a7f2a7f,0xf93b1193be3fa4f,0xb4f883b98a4f94f3,0x603d1f9b4f3bf3f8,0x91bcb1b1b33b04f2,0xb3b5b90b993bcb0b,0xe0b990b63bcb5bc,0x107f3b92f6f18129,0x2b12b14f75997f85,0xb50322524f09117f,0xb22992b3b1188002,0xb5b790e3b2b2b3b2,0x755b3]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5_4 : List (List Nat) := [[w2,w76,w26,w73,w84],[w100,w2,w3,w98,w26,w84],[w2,w1,w154,w3,w26,w73],[w122,w2,w124,w26,w73,w84],[w2,w124,w26,w73,w84],[w222,w122,w2,w26,w73,w84],[w82,w2,w3,w26,w73,w84],[w122,w2,w3,w26,w73,w158],[w159,w122,w2,w3,w26,w73],[w2,w3,w125,w26,w73,w84],[w223,w2,w3,w26,w73,w84],[w2,w3,w98,w26,w73,w158],[w2,w3,w151,w26,w73,w84],[w224,w2,w3,w26,w73,w84],[w2,w154,w3,w26,w73,w84],[w159,w2,w3,w98,w26,w73],[w225,w2,w3,w26,w73,w84],[w226,w2,w3,w26,w73,w84],[w86,w2,w1,w3,w26,w73],[w2,w1,w160,w3,w26,w73],[w164,w2,w1,w76,w26,w73],[w2,w1,w160,w76,w26,w73],[w85,w2,w3,w76,w26,w73],[w85,w2,w76,w26,w73],[w100,w2,w3,w227,w26,w73],[w100,w86,w2,w3,w26,w73],[w2,w3,w76,w87,w26,w73],[w100,w164,w2,w3,w26,w73],[w100,w48,w2,w76,w26,w73],[w100,w2,w160,w3,w26,w73],[w100,w228,w2,w3,w26,w73],[w2,w76,w87,w26,w73],[w100,w164,w2,w76,w26,w73],[w100,w176,w2,w76,w26,w73],[w100,w2,w160,w76,w26,w73],[w100,w228,w2,w76,w26,w73],[w100,w2,w76,w26,w73,w158],[w100,w105,w2,w76,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5_4 : LevelN true s41_T 5 s41_d_5_4 := levelStep_fast (nl := 180) (nx := s41_x_4) (decHints s41_P 110 [0x92b993b93b5b5bcb,0x62f927fe1f223bcb,0xf3b9d0f03b3b5b5b,0x4f3b40f3be0f09a4,0x75f1f012b64f54fb,0x93b9250f3b92257f,0x7f3b5bc4f9d99229,0xc4fbc10e5b15f5bb,0x70f20974ff0f10d0,0x7f2b01f2b9d277f2,0x2b222b49f992b2b8,0xf927bb7f92cb2b3b,0x3b1e970f29f49]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_d_5 : List (List Nat) := ((((s41_d_5_0 ++ s41_d_5_1) ++ s41_d_5_2) ++ s41_d_5_3) ++ s41_d_5_4)
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s41_l_5_0 s41_l_5_1) s41_l_5_2) s41_l_5_3) s41_l_5_4)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 358 = s41_d_5.length := by decide +kernel
def s41_d_6_0 : List (List Nat) := [[w17,w2,w1,w3,w26,w73],[w2,w1,w3,w108,w26,w73],[w2,w1,w108,w26,w73],[w24,w2,w1,w26,w73],[w109,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w111],[w16,w74,w1,w3,w26,w73],[w31,w16,w1,w3,w26,w73],[w16,w2,w3,w9,w26,w73],[w16,w2,w3,w26,w73,w84],[w48,w16,w2,w1,w3,w26,w73],[w16,w2,w1,w3,w26,w73,w184],[w161,w16,w2,w1,w3,w26,w73],[w74,w1,w13,w3,w26,w73],[w2,w1,w229,w3,w26,w73],[w2,w1,w3,w18,w26,w73],[w169,w2,w1,w3,w26,w73],[w95,w2,w1,w3,w26,w73],[w17,w2,w1,w75,w3,w26,w73],[w2,w1,w75,w3,w26,w73],[w17,w2,w1,w3,w26,w73,w114],[w2,w1,w3,w26,w73,w114],[w180,w2,w1,w3,w26,w73],[w17,w74,w1,w3,w26,w73],[w17,w31,w1,w3,w26,w73],[w17,w2,w3,w9,w26,w73],[w15,w17,w2,w3,w26,w73],[w17,w2,w3,w26,w73,w84],[w100,w17,w2,w3,w26,w73],[w161,w17,w2,w1,w3,w26,w73],[w2,w230,w1,w3,w26,w73],[w14,w74,w1,w3,w26,w73],[w2,w1,w231,w3,w26,w73],[w74,w1,w3,w8,w26,w73],[w2,w1,w8,w9,w26,w73],[w55,w2,w1,w3,w26,w73],[w2,w42,w1,w3,w8,w26,w73],[w2,w1,w3,w80,w26,w73],[w2,w1,w3,w80,w73],[w174,w2,w1,w3,w26,w73],[w232,w2,w1,w3,w26,w73],[w4,w74,w1,w3,w26,w73],[w4,w2,w42,w1,w3,w26,w73],[w4,w2,w3,w26,w73,w84],[w100,w4,w2,w1,w3,w26,w73],[w100,w4,w2,w3,w26,w73],[w161,w4,w2,w1,w3,w26,w73],[w2,w1,w6,w3,w26,w73],[w2,w6,w3,w26,w73],[w233,w2,w3,w26,w73],[w5,w2,w1,w9,w26,w73],[w74,w2,w1,w131,w3,w26,w73],[w2,w1,w131,w3,w26,w73],[w119,w74,w2,w1,w3,w26,w73],[w74,w2,w1,w3,w97,w26,w73],[w74,w2,w1,w97,w26,w73],[w2,w1,w3,w97,w26,w73],[w2,w1,w97,w26,w73],[w102,w74,w2,w1,w26,w73],[w102,w2,w1,w26,w73],[w74,w2,w1,w3,w26,w73,w83],[w2,w1,w3,w26,w73,w83],[w188,w2,w1,w3,w26,w73],[w31,w74,w1,w3,w73],[w74,w1,w3,w26,w73,w178],[w200,w74,w1,w3,w26,w73],[w74,w2,w1,w3,w9,w26,w73],[w15,w74,w2,w1,w3,w26,w73],[w74,w2,w1,w3,w26,w73,w84],[w74,w2,w3,w26,w73,w84],[w100,w74,w2,w1,w3,w26,w73],[w100,w74,w2,w3,w26,w73],[w74,w2,w1,w3,w26,w73,w184],[w130,w74,w1,w3,w26,w73],[w74,w1,w131,w3,w26,w73],[w95,w74,w1,w3,w26,w73],[w119,w74,w1,w3,w26,w73],[w74,w1,w3,w97,w26,w73],[w74,w1,w97,w26,w73],[w174,w74,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6_0 : LevelN true s41_T 6 s41_d_6_0 := levelStep_fast (nl := 358) (nx := s41_x_5) (decHints s41_P 2179 [0xa1bb558380b32422,0x70b7282847224218,0x3232e21beb38371b,0xb1b0b1b0b1b0e23b,0xf0b10b555d0b1b0,0x1bfb71b70b71e216,0x4c7e21b71b7ac1b7,0xc0b5b0b2b0bed0e2,0xfe32bbc2b5b0b1,0x3e297976676671e2,0x7552b582b1e60e29,0xc2b12230b0b32552,0xe2dc2b7cc2b72215,0xe7a6d2afc2b2ec0,0x221a11e2a227d181,0x55c50da2b0b30b31,0xbeb7744780e57722,0xd7cc2b755776677f,0xc2b0c440e7887076,0x74482b4aa1b1b2b2,0xb661b1bac1b2b644,0x1ea1b1b0aa02b552,0x27ddc21b23322382,0x6c1b221b0c441b1b,0x4c3b22821d7c5b1b,0xca212a1ec2029922,0xb20b60e22d7c44a2,0x227c920b230b6c30,0x42b22afc56bc25c0,0xb41b46aa47441b3c,0x2baa1b1b4a40455d,0x851e4db42525db54,0xa14430b0b3aa0e85,0x8c323277aa1b1b1a,0xb889c3b4343881b,0xb10b5580f1b0b1b,0xfd5580b0e878190f,0x783d81b0e718a0f1,0xbb8338832f0b8388,0xd83b8bb7881808f1,0x2b22b2b7428852b4,0x5bb7b0fbb75bb525,0x4f18f88c0f42f454,0x18d52f18830b0b3f,0x248188a62fbb3b3b,0xfe0f121277ad0faa,0x341a1a418a9da805,0x70e858d528f0b30b,0x8a815f558380b388,0x4720e527a83b8a77,0xb0fbb75577678c74,0xf4477277207d0f7,0xaa1b1b25f72f01ff,0xb55bb61b1b60e42b,0x1ea1b1b74220aa0b,0xf42f833443388322,0x1bf0f84481b1b8e0,0xb235f83b1b3b1b22,0xf3b330e245f82241,0xb8221b01f3b05fc0,0x889da8118f808983,0x8448a72f11488411,0x238f3b224a0e23b8,0xf004d93d9c92280e,0x588d08a25f1aa1f4,0x2b22445452b5a62f,0x12230b0b325521e4,0xdb4aa1b1b2a221aa,0x4a42b554641b474,0xa1b1baa441b55f88,0x61e36631b282787a,0xb3198185561e3988,0xf442b6ad0e463369,0xf646a1e647aa65,0x31b1b6a4a4045545,0xb20b21bad0b70b73,0x220b5b3b3b82f330,0xb90b0b92f48f0b27,0xb34423325b0b60b0,0xf4418a111f558380,0x1f24230ba80b8465,0x353565465a2f82f2,0x282648f2e400f644,0xb9b0b5aa3b66a2f8,0x6a0b1b0e60b67659,0xe462e46a6a1aa144,0x60b92f0b65e400f2,0x63ea3b58f3b31f1b,0xb6a0b60b1b675f0b,0xb0b72882771ea0b1,0x3b670b71768f1679,0xb72882770b0b10f,0x1b70b0e79785f557,0x41b71b7730e53799,0x3071b71b670e5774,0x26a6651f41f44377,0x122f003b9a99271b,0x41f99a93b883b199,0x230b721b23b9a3ba,0x5f95f27b23b23d7b,0x7b0010f9a0e93b9a,0x1b07a51f99a91991,0x34642421e4a12f57,0x5561e3898986863e,0x5e4641e31e419818,0x5e380e98986861e3,0x93e20e32331e21e6,0xe65e35e4641e30e2,0x363c9f3220e30b31,0x966339966771b1b9,0x577b2f3b28799669,0x2525850e87c2f454,0x83b5f88db88dbdb8,0x4581c5f81455430b,0x7d2f77e5fd5f7254,0xe1b4545679b7367,0xb7367d5f73b0e754,0x755f73c76b761f71,0x1f771f9b7767679b,0xb1bf5ff2fe2fab78,0xb560b670b0b79b6,0x8260b0b0e60b3535,0xb0b60b7706f3b82,0x5440b0b60b60b1b6,0xb71b7103f0b1450b,0x1b769b76670b9b71,0x3b0b0b3b1b71b79b,0x16f91f3b6b3b669b,0xb1b60b75f9b3b78f,0x69b69b0bd9f0b6b0,0x2f0e71e676679b76,0x1b79726f767e5f7b,0x1b71b71b677671b7,0xb702fe364b23f13f,0x9979976676671b71,0xa26f61f1e63e91e6,0xb54abd454577a177,0x515050707a0a00a4,0xf82820043f033f01,0x54a41e00b30b30e4,0x6f0b7328821e7054,0xa00e7a7070733773,0x6e40e50e012f0e07,0x1b7d2f7c2f702e46,0x1b60a7aa71b6771f,0x1f9061b001ea061b,0x42b00401144991b8,0x40e01b44601b53f4,0x10e517475454520f,0x70e57767a7a7a77,0x177144990e744a,0x46f88730b820e01b,0x1b1b47476adf0f0c,0xf574477298f2588f,0x21b01f2b30b3b263,0xe9f887133f93b288,0x3fcd4747aa72fa2c,0xf3b91f3be2f90057,0x10043f0bd10a9913,0xa41fa8ba8f8883f1,0x66fa56f1e0a0a0e0,0xf2cd0076f0e022fa,0xb1f56a1f74477286,0x5fa2b916f24db5f2,0xaa2bdd296f2cdaa2,0xcd93f0b8fb6fa6f,0xf10f78f06ff2f90e,0x51fa4b10010a9923,0xb0e07b1e0a0a0e0a,0xb47471b6a970b730,0x8fc8f772b0e754b1,0xfc6f77cc2b76677d,0x3f2b2e72b70077d6,0xe6f2bc3f2bb3f2ba,0xd3fe8f0e2b72b72b,0x3fc1fdbdb77dbc2f,0xf0455db6f3f30f6e,0xdb07fdbf6f004fd1,0x67717f14f77db0e7,0xe70724f7b0fbb76,0x27fe1f34fbb0e72b,0xb2bbb47fbb44f37f,0x2b55462bf9f677d,0xf40f2b72b702bf8f,0x1f2b64f0e2bd2f54,0x1b2e67672b57f2bf,0x2b30f2b650f09f66,0x74f667719f67f02f,0x87fab677f669b0e6,0x29f84f04556500f6,0xb0e640f7e8f764b0,0x94fab739f79b71f9,0xb9b669b1af0af97f,0xbabc4fb4fa4fa7fa,0xf49fab9b9b66b7f9,0x79b69b62af9babdb,0x1b679b672b7ebf0e,0xf59f6760e707fbf7,0x64b6669]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_1 : List (List Nat) := [[w102,w74,w1,w26,w73],[w74,w1,w3,w26,w73,w83],[w188,w74,w1,w3,w26,w73],[w74,w1,w3,w9,w26,w73],[w15,w74,w1,w3,w26,w73],[w74,w1,w3,w26,w73,w84],[w74,w3,w26,w73,w84],[w100,w74,w1,w3,w26,w73],[w100,w74,w3,w26,w73],[w74,w1,w37,w3,w73],[w74,w1,w3,w26,w73,w184],[w74,w1,w3,w129,w73],[w2,w1,w30,w3,w26,w73],[w31,w1,w30,w3,w26,w73],[w31,w234,w1,w3,w26,w73],[w31,w1,w3,w9,w26,w73],[w15,w31,w1,w3,w26,w73],[w31,w1,w3,w26,w73,w84],[w31,w3,w26,w73,w84],[w100,w31,w1,w3,w26,w73],[w100,w31,w3,w26,w73],[w31,w1,w3,w26,w73,w184],[w161,w31,w1,w3,w73],[w2,w1,w235,w3,w26,w73],[w2,w235,w3,w26,w73],[w236,w2,w3,w26,w73],[w2,w1,w237,w26,w73],[w238,w2,w1,w26,w73],[w239,w2,w1,w3,w73],[w2,w42,w1,w3,w26,w73,w178],[w39,w2,w1,w3,w26,w73,w178],[w179,w2,w1,w3,w26,w73],[w2,w1,w3,w120,w26,w73],[w2,w1,w3,w120,w73],[w200,w2,w1,w3,w9,w26,w73],[w200,w15,w2,w1,w3,w26,w73],[w200,w2,w42,w1,w3,w26,w73],[w200,w39,w2,w1,w3,w26,w73],[w200,w48,w2,w1,w3,w26,w73],[w2,w1,w240,w3,w26,w73],[w2,w240,w3,w26,w73],[w241,w2,w3,w26,w73],[w204,w2,w1,w3,w9,w26,w73],[w204,w2,w1,w3,w26,w73],[w2,w42,w3,w9,w26,w73],[w39,w2,w3,w9,w26,w73],[w2,w3,w9,w26,w73,w84],[w100,w2,w3,w9,w26,w73],[w2,w1,w37,w9,w26,w73],[w48,w2,w1,w9,w26,w73],[w2,w1,w242,w9,w26,w73],[w243,w2,w1,w9,w26,w73],[w2,w1,w3,w137,w9,w26,w73],[w2,w1,w3,w137,w26,w73],[w207,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w158],[w105,w2,w1,w3,w9,w26,w73],[w105,w2,w1,w3,w26,w73],[w161,w2,w1,w3,w9,w26,w73],[w216,w2,w1,w3,w26,w73],[w2,w1,w3,w9,w26,w73],[w2,w1,w3,w50,w26,w73],[w2,w1,w3,w26,w73,w116],[w15,w39,w2,w3,w26,w73],[w15,w2,w3,w26,w73,w84],[w161,w15,w2,w1,w3,w26,w73],[w205,w2,w1,w3,w26,w73],[w2,w1,w3,w43,w26,w73],[w2,w1,w3,w26,w73,w163],[w2,w42,w3,w26,w73,w84],[w2,w42,w1,w3,w26,w73,w184],[w206,w2,w1,w3,w26,w73],[w2,w1,w3,w244,w26,w73],[w2,w1,w3,w26,w73,w201],[w245,w2,w1,w3,w26,w73],[w39,w2,w3,w26,w73,w84],[w100,w39,w2,w3,w26,w73],[w100,w2,w3,w26,w73],[w122,w2,w1,w3,w26,w73,w84],[w122,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6_1 : LevelN true s41_T 6 s41_d_6_1 := levelStep_fast (nl := 358) (nx := s41_x_5) (decHints s41_P 2074 [0x654f7d3f7de69b66,0x4b79f7c7f3af761b,0xaf6af5af4af4b1e6,0xaf39f4b1e64b64b7,0xf0e0707a0ac7f4b3,0xf2bd1f2b009af08a,0xf001cf684f604b0c,0x5054520f2cf0e0aa,0xcf4cf772b73cf2e7,0xf4b0e707a0766775,0xe04b0e00e7a0779,0xf730f7609f34fa3f,0xaf2e62b0e61bbe0d,0xb0e6daf662b6cafb,0x9f0655657cf66cfc,0x2b3f0df764b08cf8,0xcf62b0e50e62b667,0x50fe1f2b02bacf09,0x62beaf1e62b661b6,0x64f27fc1fb3f64b6,0xd1f708af0a4afa7f,0x8beafbaf8b7f0df7,0x604b0e0d7f02b3e0,0xdcfccf0e0bcf689f,0xa4f67f8b2b050505,0x9af0e0a05af8b59f,0xdfdf0dfcf0df0e0,0xf8b5e04b0ff0dfef,0x201df4e0fcf8bec,0x72b301df7d7f3e,0xb2b501df401df2b6,0x601df02b0e500662,0xb4f2b37fe3f2b02b,0xe04b2bcaf2b0a6af,0x2b0e04b00d7f02b2,0xdf2b801df2b701df,0x1df4b2ba01df901,0x4b0d7f0c01df2e0b,0xa07af4b69fc4f19f,0x4ff6fc3fbe04b3e0,0x4f6646600f66f1f4,0xdaf3e604b4b00e67,0x66000e501e4b00e6,0x1b677f0664b60e0,0x2b89f2b004b784f7,0xb4b3e061e04b064b,0x7f07fe6f60505054,0x4b64b2af4b657f4,0x60e0aaf0040020f0,0x80e52e06de064b4b,0x80e4bb54525820e4,0x55bb30b83a88bb1b,0xbb42b42b0e41a818,0xb1b6aabbbb1b1b44,0xb4aa0aa0bb55bb61,0x1b2b6442b0e42b42,0xb552b661b1bd01df,0x1ea2b2b1b1b0aa02,0x61b1b41b41b61b1b,0x2b60bffaf2e62b0e,0x1df99f065565b0e6,0xb6641b1b41bf6011,0xb02b311df0655662,0x62b2bf1e62b660e1,0xfaf8ba4a402ea3bf,0xe0e7f02b3e08b2bf,0x50e0711df699f60,0x1ea2e0a01ea2b05,0x911df8b811df8b5e,0xf2b6004aa4e7f9e0,0x662b2bb11dfa11d,0xbf2b0a02ea02b055,0xe0e7f02b2e07b2b0,0xd11dfc11df2b1ea1,0xe7f2e0e11df7b2b,0xb1b6ee0a0e0a01ea,0xf2b001b41b401b01,0x3e061e0020df2b99,0xa0e56e0a1e060505,0x1bf60e0a006aa61e,0x2827a8877e063bf,0x831e180808989110,0x97a8871e1855030b,0x89891e100700797,0x19e25e11e03e1808,0x1e100700797973e,0x970b71b71b75e11e,0x90b0b91e1007007,0xe35e10b00b03e11e,0x70071b71b71e19,0xe071e077e11e03e1,0x93e19797a7a71e15,0xdf2421f11df7e11e,0xdf2b4485121df021,0x8380b34421125221,0x53f4418a1321df55,0x415150541ba81b84,0xdf8282402e420f04,0x30b300221df00121,0xe05705441b001b0b,0x2e420f2e41b2e41,0x21df421df1e1b1e4,0x1ea0721df621df5,0x820aa001b1b01e1b,0x821df1479a88730b,0x7a827a2743b227a2,0xe4740b7671921df8,0x808989114042421,0x1e1855030b831e18,0x8089891e11e406e4,0xe1be25e11e03e180,0xe11e01e11e402e43,0x23321e80b8432325,0x1a21df557370e273,0xb0e70b78817b21df,0xf2d21dfc21df71b1,0x6232320e682fe21d,0x5cb0e60e2f21df82,0x3231df8131dfa9f5,0x8331df2253553388,0x58583b0e6220e63b,0x88c21df93b431df8,0x9228531dffafbafa,0x808631df8383993b,0x183811314bf98818,0x23931df0e28831df,0x95b82a31df292332,0x20bfcafa3dad21df,0x9f00c31df995bf92,0xdaf61b30e1b1991b,0x32b399660e323366,0xb20b6969955930b,0xb6c60b335255220b,0xb50b5bf3b6633663,0x6630e1be31df0b50,0x31df399663323233,0x41df1b0b990b363f,0xb0b220b0b20b0b0,0xb33141dfcb0e0b22,0xb993bcb335bcb3b5,0x850b238326cf90e0,0x35667cf688f47478,0x25c31df631df8835,0xbf241df1880b0b25,0xb0e87448441df616,0x9f86618541df1680,0x84799f89f90b87cb,0x90b988988a9f80b4,0x289585641df80b0b,0x197447880b891323,0x190e2741df113931,0x5f1d88841df556bf,0x1df9111df8cf95b3,0x98431df131df9982,0xb0b9e31df9894bf,0x86bf30b82941df99,0x1df15441df91bf08,0x557380b332232294,0xb2217b41df1a41df,0x822c41df71b1b770,0x20e323366484730b,0x185560b30b323288,0x669cf663f4747198,0xb52d41df22535322,0x17bf2b1220b0b850,0x1dfacf45f2f41df6,0x92051df292474731,0x810b0b12319130e2,0xe257bf5151df0b1,0x32b3b2051df55826,0x41df2a2663b2b223,0x21291d41df20282c,0x333b251df2bfeaf9,0x227bf00e23b351df,0x225223bff41df53b,0x51df1bb558370b35,0xdf2e21dfbb722174,0x52266474760b2551,0x560b60b60e23b353,0x1df001651df0b185,0x2202f21df47470f1,0x751df12510150e20,0xe25850e00b30b30,0x82923b2002551dfa,0x55851dfa9f021201,0xa9f920b21751df22,0x2552370b32552882,0x1df2b78817951df1,0x4760b2ba51df2b23,0x882b3b5353886647,0x1b51df0b125520b6,0x31df4747921df0e0,0x1051808bf08002b3,0x85252000b30b3510,0x808380b3887440e,0x51df8a808083b80e,0x888bf08122983b8a,0x5583b80051588511,0x522d51df3b200e28,0x9b9f2b92baa4d825,0xe9121be200100122,0x1125e11e01e13e01,0x172889bf1e8493b2,0x377f51df0b73270e,0x8871221061df5573,0x51df531df7aa77a7,0xaa2]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6_2 : List (List Nat) := [[w100,w2,w3,w26,w73,w84],[w100,w2,w3,w26,w84],[w159,w2,w1,w3,w26,w73],[w2,w1,w3,w98,w26,w73,w84],[w2,w1,w3,w98,w26,w73],[w122,w2,w3,w26,w73,w84],[w180,w2,w3,w26,w73,w84],[w48,w2,w3,w26,w73,w84],[w2,w3,w26,w73,w84,w158],[w159,w2,w3,w26,w73,w84],[w2,w3,w98,w26,w73,w84],[w245,w2,w3,w26,w73,w84],[w85,w2,w1,w3,w26,w73],[w2,w1,w3,w76,w26,w73],[w2,w1,w76,w26,w73],[w2,w1,w181,w26,w73],[w2,w1,w3,w87,w26,w73],[w2,w1,w3,w26,w73,w84],[w100,w48,w2,w1,w3,w26,w73],[w100,w85,w2,w3,w26,w73],[w100,w2,w3,w76,w26,w73],[w100,w2,w76,w26,w73],[w100,w2,w181,w26,w73],[w100,w2,w3,w87,w26,w73],[w2,w3,w26,w73,w84],[w100,w48,w2,w3,w26,w73],[w2,w1,w3,w72,w26,w73],[w246,w2,w1,w3,w26,w73],[w48,w2,w1,w26,w73,w184],[w2,w1,w3,w247,w26,w73],[w2,w3,w247,w26,w73],[w248,w2,w3,w26,w73],[w2,w1,w249,w3,w26,w73],[w209,w1,w3,w26,w73],[w250,w1,w3,w26,w73],[w2,w1,w251,w3,w26,w73],[w2,w251,w3,w26,w73],[w2,w252,w3,w26,w73],[w2,w1,w210,w3,w73],[w2,w1,w3,w26,w253,w73],[w2,w3,w26,w253,w73],[w254,w2,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6_2 : LevelN true s41_T 6 s41_d_6_2 := levelStep_fast (nl := 358) (nx := s41_x_5) (decHints s41_P 1164 [0x29922abf922a2a2,0x919911ea1aa10e02,0x90e1be21e010011e,0xfe7fa00d7fcd93ba,0xf3b8893b009a889b,0xb0e10b37447088bb,0x221361df550b8830,0x80b711dfbcf3b2d1,0xf90b993b851df0b8,0x47885bbf881212cc,0x831df00dcf073f47,0x80081051015351df,0x225883b00b30b300,0x1df3b461df988005,0x83f99661df3b56,0x6f3b0ea12a1761df,0x61df861dfa881ea5,0xf808983b8a89bfa9,0x88a66f889da8a61d,0x9008baa3b8a3b88a,0xe09003b883b10010,0xecf93b3b003b93b2,0xb61df8861df811df,0xdf890e80e93b9a88,0x8989088d61df8c61,0x88e61dfaa3b884bf,0xf991291f61df003b,0xe93b961df911dffc,0x3f3b93b071df8980,0x1df076fa171dfa8,0x61df3b03b93b9002,0x82e0120188071dfc,0xb8271df8a8bbf008,0xb800888bf0808983,0x110e271228080883,0x8a1371df557370b3,0xa2931df7aa722721,0xdf474790b0b93b22,0x2190b2e2a11df401,0xb90e293b20b3131,0x55471df0b90b90b9,0x1df238f1e219810b,0x501dfa1f5b0b0b57,0x5b5b9b11df5b2b2b,0xf22d51df2e292e29,0xb2b0b671df0e2ab,0x9cb2b90b741df0b9,0x23e31e93e61e31e2,0x47471e65e30e293e,0xa31df00601df0b1f,0xb320220251210512,0x2882005805220b30,0x1182828282484700,0x158500b3830e1212,0xb9f70f230b0b2622,0xdf0e2a2a23b95bf2,0xf922a0e2871df771,0x71df00dd995f971d,0x71df20eaa6f1aa1a,0x92b71df292991e27,0x95fac71df9a5f5b9,0x2b922c11df901dfa,0xe71df1e9d71df9,0x2871df2e21991cbf,0xfabf22081df2e292,0xb6f5b281df5b181d,0xd11df5b2b2ba01df,0xf2b2b381df95b5b9,0x9681df581df9481d,0x2e93e293e29cb2b9,0xdf7b2b2bb01dfb8f,0x81dfb71df2de9e11,0x2badd00e20200e20,0x92b900c01df093fa,0xe01e900100122cbf,0x891e11e0a88a1e13,0x70f221108801e198,0x10f03b9d71dfcbf2,0x9001001090070faa,0x61e366484781b2e0,0x7198185563535988,0xe00b00e0b2882744,0x10b0b1330b60b0b2,0xb550b90b1e051551,0x30048471b881b330,0x501e31e18080111e,0xe01b881b1e31e185,0xe180801e15e31e13,0x3e11e20e32331e27,0xb5e11e31e13e01e3,0x861e36631b484781,0x6319818556133198,0xf0b91e11e406e493,0xb03e11e0990b041d,0x970b7a7a77e10b00,0x90b0b91e1007007,0x8a5e10b00b03e11e,0x80b8911004847a8,0x1855030b831e1808,0x13e090b0b9a88a1e,0xb03e1808080b891e,0x90b0b91e25e10b00,0xb03e17e21e13e0,0xb0b63e01ea5e10b,0xb141df0b61e01e16,0xa7e100b0b03e1960,0x808989484700a88,0x11558500b3833e18,0xe01e1a88a3e01e95,0x27e108801e198891,0xe01e13e01e93e1be,0x5e11]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_d_6 : List (List Nat) := ((s41_d_6_0 ++ s41_d_6_1) ++ s41_d_6_2)
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := (LevelN_append (LevelN_append s41_l_6_0 s41_l_6_1) s41_l_6_2)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 202 = s41_d_6.length := by decide +kernel
def s41_d_7 : List (List Nat) := [[w16,w2,w1,w3,w26,w73],[w2,w1,w13,w3,w26,w73],[w17,w2,w1,w3,w26,w73],[w14,w2,w1,w3,w26,w73],[w0,w2,w1,w3,w26,w73],[w2,w1,w3,w8,w26,w73],[w4,w2,w1,w3,w26,w73],[w5,w2,w1,w3,w26,w73],[w74,w2,w1,w3,w26,w73],[w74,w1,w3,w26,w73],[w31,w2,w1,w3,w26,w73],[w31,w1,w3,w26,w73],[w255,w2,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w178],[w200,w2,w1,w3,w26,w73],[w256,w2,w1,w3,w26,w73],[w2,w23,w1,w3,w26,w73],[w2,w1,w3,w9,w26,w73],[w15,w2,w1,w3,w26,w73],[w10,w2,w1,w3,w26,w73],[w2,w42,w1,w3,w26,w73],[w39,w2,w1,w3,w26,w73],[w2,w257,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w84],[w2,w3,w26,w73,w84],[w100,w2,w1,w3,w26,w73],[w100,w2,w3,w26,w73],[w258,w2,w1,w3,w26,w73],[w2,w1,w37,w3,w26,w73],[w48,w2,w1,w3,w26,w73],[w2,w1,w242,w3,w26,w73],[w2,w1,w3,w26,w73,w184],[w259,w2,w1,w3,w26,w73],[w243,w2,w1,w3,w26,w73],[w2,w1,w3,w129,w26,w73],[w161,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 202) (nx := s41_x_6) (decHints s41_P 2187 [0x260f5d2231e2eb22,0x12ac25250e2fb31e,0x47472e24210e24c2,0xbc2247471c474ed7,0xcc1b2b1b0e25c6e2,0x242aec2baa1bdc1b,0x4eb6e4fc2e42e244,0x348a2a8282828282,0xe454546d4341b0e4,0x21ea5e1b14a0e410,0x1b0d87d3b380e40e,0xc186c2c585bb0c83,0x724244221a2d81d7,0x247478c4743c7474,0xf828282880f29c8,0xb1b3b1b3b1b8fd29,0xe2422aa0fbbaa1b3,0x25250e230e21b231,0x4242e210e2a2123d,0xb0e2a7e25e432f2e,0x8f0e31b331ea5e1,0x9313635353e320e3,0x4672e343474710e3,0x91e61e3497947647,0x443431e41e65e33e,0xbb0f0b35e44d42e3,0xf42f420e4241b30,0xb341b491ea93b66c,0xb1b3a0b30b1b39b0,0x4554454f4f18f440,0xe36a6914a0e410e,0x70e421b0d71b1b27,0xb1b171b1b575652f,0x4344334747198d71,0xb347471b47462f73,0xf3b93b66d0f30b0,0xb30b30b399d05fe,0xf1e3433628f690b3,0x53e301f21e3f0f15,0x31e410e393136353,0x72f33495e464342e,0x92e36333e91e60e3,0x5f25f270e51e60e3,0x55f38f37245f0c73,0x2f300f652f765fad,0x11f792f48f175458,0x732f43c7fc4ed710,0xf543e56462f74d46,0xf60431f7a2f40721,0x10f68f01e5675f58,0x1f01e51b5041f85f,0x9fa5f95f1e5a5065,0xf6c5fb5fc2f6b2fc,0x60d2fe5f0521f5d5,0x2f81f01e5671f61f,0x1e506f50f5ff2fe,0xf4244e591f50603f,0x530e41b43420e416,0xe41c410e4a41454,0x545441b0e460e48c,0xb644a0e4042e521f,0x1e501ea01e561b1,0x9f478f45a1e5061b,0x604a4521f5641b4d,0xbd23f01e5613f26f,0x636f01e5043f33f,0x20f1e1a11553f1e5,0x8f91e188f21e146f,0x151551e163f31e19,0x474747470e1e9f01,0xe01e92e141047407,0xe492e45e11e03e11,0x92e1441411e4a2f2,0x1ea173f00cd91b1b,0x1b00983f420e4241,0x11b430e4341991,0x450e45456f4a8f41,0x2a2d7aa270e14a45,0x75011f7398d7aa37,0x94749747470e4aa5,0x91414411a47431f7,0x1a1f0086f976f66f,0x11991b1f00911ea,0x1e1dd96f1e140e10,0x50e130e190e1a6f2,0xe11e406e40e10151,0x11e03e11e01e9142,0xe31e2331b340e35e,0x5353e32331e93e61,0x22e32310e3931363,0x8bc21e65e30e293e,0x72f30bb0f0b329c8,0x8f41b0d848b8fb6f,0x6f1b926f1b6661f5,0x2893f22e32232396,0xe28c6f2d8f82c8f8,0x3f3a3f0b30bd6f30,0x8e8fe6fc3f0b30bb,0xe3fc1f819d3f8565,0x240e26f3f691830f,0xe204f220e3d1f0e,0xe207f212f6f2525,0x5f30b0b3280f1e21,0x6f1b913f1b6671f7,0x214f2e2323223397,0xb30b30b30e217f2,0xe340e3624f690b3,0x3635353e304f331b,0x31b33288210e3931,0x282322e31e93e60e,0x692e362e38929828,0xf63e234f240e21e,0x5086fcd03e56d0fc,0x252530e2e1f2320e,0xe293f2210e227f21,0x1e50e237f0e23e50,0x842b0c81e50644f0,0xf9f3b380e547f2b4,0xf8f2b1852536d3f8,0x63b3b628821040f8,0xc8f820a1f73f03e5,0x254f822e525814f2,0x11e5063b01e5864f,0x3e01e91e211a140e,0x130e190e1f1f23e1,0x1215e20e1015150e,0xf8a85c25e11e02e,0x81f68f93ba9a29,0x4809f57f1aa123fa,0x817f2d8f8924a2d8,0x12154f8020837f29,0x3b0092e102f50f22,0x7f3b38c1f8391991,0xf85874f19f10016,0xf10f9e0fa90e2504,0xfa77f1aa1bda00e2,0x9f9199184f009a87,0x97f094f100139f92,0xe240e202ff1f50f0,0x7f1af22320e10af0,0xf25250e2a4f31e2a,0x22fd2a0e2c4f22b4,0xfa00f2f85f905fa9,0x90e2c6f0e21aa133,0xf221164f0e200e2,0x991b7f00912102f5,0xfdbf249f2a210011,0x50ffbf202ebf922a,0x5f41f99da959f02f,0x9f0091aa143fa00f,0xa0e141e100119916,0x30e190e159fc4f11,0x928820e1015150e1,0x828282821e13e01e,0x31e1b5e11e0122e1,0x6f51b53e31b340e,0x3233af0e309902e5,0x1e901e50e3d6f1e,0x3e510e39313531e5,0x2f0b591e50e390e3,0xf0b6620b6640b465,0xb6610b531e526d3,0xb31b3b1bcc10c7f,0xb30b1f1b03e530b,0x84f3b01e5630ba3f,0xf0b32e535069fb7f,0xe11e1b1e50b6379,0xf4e13e01e3111b14,0x33116af1215af14a,0xe135e11e00e3b3f,0x6e1311e30e101515,0x930ba0b31b3b1bdc,0x99136f1b0003f51f,0xb0b3498d0b40b991,0x2911e913b0044f30,0xb30b939920bc1f0b,0x91003e13313179f0,0x343e350c7f0b50b9,0xe120e37af0e31b0e,0x1e1b933635350e30,0x9916600660e31b33,0x2e311e9160061e31,0xf42e100113133116,0xf0cf1e19afa1e18a,0x51e1911aaf21e11c,0xa1ba0e12cf011515,0xb31e13e030b0b31b,0xb33e11e0930bc3f0,0x961ea2e132e10b30,0x91f5a511a140e169,0x3cf0e169961e12e5,0x11e5115cf1214cf1,0x5151e11e5113196e,0xe0404011f05515e,0x7f0e0302040f0e02,0x6aa0faec1e51530c,0x153f5a3e5628fa,0x1e011e5624ff3f61,0x2e51510011e5951]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 36 = s41_d_7.length := by decide +kernel
def s41_d_8 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 36) (nx := s41_x_7) (decHints s41_P 44 [0xced4cacfb60f5deb,0xdfcecdccc555cbc1,0xd557c6c2c0c0d7d6,0xd90f80f9c8c3c2d1,0x4d08f32f3da0f55f,0x542f5b0f]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 0x5055766650557666
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s42_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s42_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s42_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s42_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s42_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s42_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xf0f00000f0f0,4,[0,1,3],false) := mkSlice (w := 4) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s42_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s42_B s3_B s3_L (by decide +kernel)
def s42_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f00000f0f0,4,[0,1,3],false),(0x303030303030303,4,[0,3,4],false),(0xff000000ff00,4,[0,1,2],false),(0x3030303030303030,4,[0,3,4],false),(0xf000f000f000f,4,[0,1,4],false),(0x1111111111111111,3,[2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(3,0,2)]),(1,[(1,1,3),(3,0,2)]),(6,[(3,0,2)]),(10,[(1,1,2)]),(5,[(1,0,3)]),(2,[(1,0,3)]),(1,[(1,1,3)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,5,6,9,10,12,13,14,16,18,20,22,28,30],[0,3,4,7,8,11,15,17,19,21,23,24,25,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x2,0x4,0x20,0x40,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x400000,0x10000000,0x40000000]
def s42_QM : List Nat := [0x1,0x8,0x10,0x80,0x100,0x800,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 19 19 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[5,8,6,4,0,10,1,2,3,16,19,13,11,17,20,14],[7,9,12,21,22,15,18]]
def s42_d_4 : List (List Nat) := [[w260,w3,w26,w178,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 0 []) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 1 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w31,w2,w3,w73,w84],[w2,w3,w26,w178,w84],[w2,w3,w26,w73,w84,w261],[w260,w2,w3,w26,w73,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 1) (nx := s42_x_4) (decHints s42_P 34 [0xb190b4bab14b0b11,0xe21a93391921b110,0xa731b977110]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 4 = s42_d_5.length := rfl
def s42_d_6 : List (List Nat) := [[w2,w1,w8,w26,w73],[w31,w2,w1,w3,w73],[w2,w1,w3,w26,w73,w178],[w2,w3,w26,w73,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 4) (nx := s42_x_5) (decHints s42_P 104 [0x6b5b1e87e00e61e0,0x41e25e8583e26b5b,0x11e5be015517e50e,0x31e0155117b1ba7b,0x72b7333b32b0e303,0xe20341418686212b,0xb90e33b33a2e1bb2,0x20e32331e2129b98,0xe71e1311e31e]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 4 = s42_d_6.length := rfl
def s42_d_7 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 4) (nx := s42_x_6) (decHints s42_P 29 [0xb33b2e40e6a661e7,0xe79b771e41e6308,0x1e41e63e4]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T : Nat := 0x5f6c6c005f6c6c
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s43_B s28_B s28_L (by decide +kernel)
def s43_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,3,5,6,10,11,13,14,16,17,18,19,20,22],[0,1,4,7,8,9,12,15,21,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x4,0x8,0x20,0x40,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000]
def s43_QM : List Nat := [0x1,0x2,0x10,0x80,0x100,0x200,0x1000,0x8000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_6 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x1ffe0]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 0x505f7f6c505f7f6c
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s44_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s44_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s44_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s44_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s44_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s44_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (0xff00ff00ff00ff00,4,[0,1,2,4],true) := mkSlice (w := 8) s44_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s44_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SliceProp true s44_R s44_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_9 : SliceProp true s44_R s44_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_10 : SliceProp true s44_R s44_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_11 : SliceProp true s44_R s44_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s44_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_12 : SliceProp true s44_R s44_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s44_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_13 : SliceProp true s44_R s44_T (0x1111111111111111,4,[2,3,4],false) := mkSlice (w := 0) s44_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_14 : SliceProp true s44_R s44_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s44_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_15 : SliceProp true s44_R s44_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s44_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_16 : SliceProp true s44_R s44_T (0x33003300330033,4,[0,2,4],false) := mkSlice (w := 0) s44_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_17 : SliceProp true s44_R s44_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s44_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_18 : SliceProp true s44_R s44_T (0xf0f00000f0f0,4,[0,1,3],false) := mkSlice (w := 4) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_19 : SliceProp true s44_R s44_T (0xcc00cc00cc00cc00,3,[0,2,4],true) := mkSlice (w := 10) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_20 : SliceProp true s44_R s44_T (0x3333000033330000,3,[0,2,3],true) := mkSlice (w := 16) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_21 : SliceProp true s44_R s44_T (0xcccc0000cccc0000,3,[0,2,3],true) := mkSlice (w := 18) s44_B s3_B s3_L (by decide +kernel)
def s44_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],true),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xaaaa0000aaaa,4,[1,2,3],false),(0x505050505050505,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0x3030303030303030,4,[0,3,4],false),(0xff000000ff,4,[0,1,2],false),(0x1111111111111111,4,[2,3,4],false),(0x2222222222222222,4,[2,3,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0x33003300330033,4,[0,2,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xf0f00000f0f0,4,[0,1,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],true),(0x3333000033330000,3,[0,2,3],true),(0xcccc0000cccc0000,3,[0,2,3],true)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_21
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(12,[(0,0,2)]),(15,[(1,1,2)]),(11,[(1,0,1)]),(18,[(1,0,2)]),(13,[(0,0,2)]),(9,[(1,0,2)]),(1,[(1,1,2),(1,1,3)]),(0,[(0,0,1)]),(1,[(1,0,3),(1,1,3)]),(0,[(0,0,1),(0,1,3)]),(0,[(0,0,1),(2,2,3)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(0,[(0,0,1),(1,2,3)]),(1,[(1,0,3)]),(0,[(0,1,3)]),(9,[(2,0,2)]),(0,[(3,2,3)]),(8,[(1,0,2)]),(1,[(2,2,3),(1,0,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(2,1,2)]),(1,[(1,2,3)]),(0,[(1,2,3)])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,3,5,6,8,9,10,11,12,13,14,16,17,18,19,20,22,28,30],[0,1,4,7,15,21,23,24,25,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x4,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x10000000,0x40000000]
def s44_QM : List Nat := [0x1,0x2,0x10,0x80,0x8000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 46 46 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[2,3,8,9,11,5,12,4,15,18,22,0,13,1,7,6],[23,27,19,16,10,46,48,47,49,55,25,51,52,54,56,26],[53,50,36,57,58,60,61,62,24,59,63,64,20,65,67,68],[39,69,70,29,14,40,37,66,71,72,73,74,44,28,30,31],[32,38,42,33,34,35,41,43,17,21,45,75]]
def s44_d_3 : List (List Nat) := [[w243,w262,w263,w84],[w264,w263,w84],[w0,w265,w263,w84],[w262,w264,w26,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_3 : LevelN true s44_T 3 s44_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 8 [0xaa4c6baa4c4c]) s44_cfg (LevelN_nil true s44_T 2) rfl rfl (by decide +kernel)
def s44_x_3 := toC16 s44_d_3
theorem s44_n_3 : 4 = s44_d_3.length := rfl
def s44_d_4 : List (List Nat) := [[w266,w0,w3,w26,w84],[w262,w3,w263,w73,w84],[w243,w0,w263,w84],[w266,w0,w3,w263,w84],[w0,w1,w265,w263,w73],[w262,w3,w26,w267,w84],[w243,w0,w26,w84,w268],[w243,w262,w0,w26,w84],[w0,w269,w26,w73,w270],[w271,w0,w269,w26,w73],[w272,w2,w3,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 4) (nx := s44_x_3) (decHints s44_P 35 [0xcabbacb6ba6baba4,0x6bbb88a5bab6baa4,0xbaab4cdb9d6b9d4c,0x7b1e5b445]) s44_cfg s44_l_3 s44_n_3 rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 11 = s44_d_4.length := rfl
def s44_d_5 : List (List Nat) := [[w0,w3,w26,w263,w73,w84],[w48,w0,w1,w263,w73],[w0,w1,w3,w263,w73,w273],[w0,w1,w3,w26,w73,w274],[w266,w0,w1,w3,w26,w73],[w0,w3,w263,w73,w84],[w243,w0,w1,w263,w73],[w0,w1,w3,w263,w73,w274],[w266,w0,w1,w3,w263,w73],[w275,w0,w3,w73,w84],[w0,w3,w26,w267,w84],[w276,w0,w1,w3,w26,w73],[w0,w3,w26,w73,w84,w268],[w262,w0,w3,w26,w73,w84],[w243,w0,w26,w84],[w0,w269,w26,w73,w84],[w0,w3,w26,w73,w84,w270],[w271,w0,w3,w26,w73,w84],[w277,w0,w1,w73],[w2,w269,w26,w84,w184],[w2,w3,w278,w73,w84],[w2,w269,w3,w26,w73,w270],[w271,w2,w269,w3,w26,w73],[w2,w3,w129,w84,w270],[w161,w271,w2,w3,w84],[w5,w3,w26,w73,w84,w270],[w122,w2,w3,w26,w73,w270],[w271,w5,w3,w26,w73,w84],[w271,w122,w2,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 11) (nx := s44_x_4) (decHints s44_P 255 [0x838ab25b5ba420ea,0x382eadcdc83a8338,0xb1baab72002ba728,0x5baa6bcb0e1ba1bf,0xb1bdbfbfb6bbba5b,0xc80e36c0e820f381,0xadb38fb831eabbad,0xba1b1b5b1b3ea1ba,0x1b221b1b5b6b0ea5,0xe246b9a0c1b221b,0x26b1c1b3044aa96b,0x26b5c0ccb42421b4,0xbaa40f22a2e230f2,0x21ea5c6b1c6b0eab,0xa6b6ba6b6b90e6b2,0xeb2c5b9442246b2a,0xb450f5b46b2caa44,0xe21e83e35beba246,0xb445b6b447e21e31,0xf7b7b5b5b6b6b46,0xeb445b7b8b62c7b6,0xb5b65b7bad0e5b8b,0x3c7b0e63c7b67b67,0xd70f5b7b0e5b6699,0x1b25b24a]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 29 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[w0,w1,w3,w26,w263,w73],[w0,w1,w3,w263,w73],[w275,w0,w1,w3,w73],[w0,w1,w3,w26,w73,w267],[w0,w3,w26,w73,w84],[w0,w1,w37,w26,w73],[w48,w0,w1,w26,w73],[w0,w1,w242,w26,w73],[w243,w0,w1,w26,w73],[w0,w1,w3,w26,w73,w273],[w38,w2,w3,w26,w73,w84],[w2,w3,w26,w84,w184],[w243,w2,w3,w26,w84],[w2,w269,w3,w26,w73,w84],[w279,w2,w3,w26,w73,w84],[w2,w3,w129,w26,w84],[w161,w2,w3,w26,w84],[w2,w3,w26,w73,w84,w270],[w271,w2,w3,w26,w73,w84],[w280,w1,w3,w26,w73],[w281,w1,w3,w26,w73],[w2,w282,w3,w26,w73],[w2,w3,w247,w26,w73],[w2,w1,w3,w283,w73],[w277,w2,w1,w3,w73],[w284,w1,w3,w26,w73],[w250,w1,w3,w26,w73],[w2,w251,w3,w26,w73],[w2,w3,w26,w253,w73],[w2,w285,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 29) (nx := s44_x_5) (decHints s44_P 915 [0x1b41e1b87881e737,0x32bcb83e31bab1b4,0x8bb877830802b02b,0x787733e726cdb2fb,0x30e1b0c3e1b1e31e,0xb2c5cfb1c2e3cb2e,0x1e30e1b81b1b787f,0xb1e31e733e71e838,0x72782e30e1beb1b1,0xb41b1b3c91b2722e,0x2b32b23323931b41,0xe2778c8db80202b0,0x3c92eba1b0cab1b0,0x94a9ec1b9c1b921b,0x4bc9ac2429442294,0xfcacca25b0e92949,0x4be32b332b3e30e4,0xe3230e09a4aa4848,0xe035e080f001e820,0x393883cb83434322,0xe30e89880e495e49,0x23223e32b222b221,0x20e00d8ae284a46e,0x4320088e090f001e,0x21e41e28831c8343,0xa7db78bb7e2ac242,0xa32291e8a4a0f499,0x1b880e2828080303,0x665b67b144661b22,0x6446997b3b3b7b11,0x2642421e46697b44,0xe42424421d26b25b,0x45b61d60e11e42d3,0x145e140b440b2e46,0x4ae2ac422bd1162e,0xbc96b21b21b1e65e,0xb7bcd7b6b63b3b99,0x9441140e0b6b1666,0xb943b3b4492d947b,0x3b1b3b23b444d3d5,0x3b3b443b63b7b3b9,0x3b7b93b43b3b4499,0x5e21e11e2923b47b,0x16111e91e60e1411,0x40e6221e66d665d1,0x5b0b0e60b60e1646,0xb2b0f26265b2925b,0xe697b95b0e696627,0xb3b1b3bedddcc7d2,0x3b6b3b3d61d67b23,0xb60e3b0e66d6643b,0x21b3b3b8b3b63b63,0x7b13b3b6b447b1b2,0xffdfc661160e0b,0xb67d1e67b4d65b7b,0xe02b01e78b63b63,0xe44b4b41e07e72b,0x74b84b85e0300e49,0x1e07e72b0e02b01e,0x41e55e00e46441e5,0xe01e61e53e043b3b,0x55e03b4463b41e51,0xe12e23b3b2e2321e,0x60e13112e33b3b31,0x22e10b10b113b63b,0xe31e124b4b2e232e,0x34b4b33e164b4b61,0x20d33e21e19e55e1,0xb01e77e11e31e12e,0x21e41e05e72b0e02,0x28821e022e024494,0xe11e72b0e02b01e7,0x1e15e03e11e41e01,0x1e11e23e023b3b2,0x10b10b113b43b41e,0xb21e51e2821e15e0,0x83b3b81e51e123b3,0x210b10b3e11e51e1,0x124b4b2e29223b3b,0x13b4b4b63b93b91e,0x5e164b4b610b10b1,0x16]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 30 = s44_d_6.length := rfl
def s44_d_7 : List (List Nat) := [[w0,w1,w3,w26,w73],[w2,w3,w26,w73,w84],[w2,w1,w37,w3,w26,w73],[w2,w1,w3,w26,w47,w73],[w38,w2,w1,w3,w26,w73],[w48,w2,w1,w3,w26,w73],[w2,w1,w242,w3,w26,w73],[w2,w1,w3,w26,w73,w184],[w259,w2,w1,w3,w26,w73],[w243,w2,w1,w3,w26,w73],[w2,w1,w3,w129,w26,w73],[w2,w1,w3,w26,w73,w273],[w161,w2,w1,w3,w26,w73],[w134,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 30) (nx := s44_x_6) (decHints s44_P 867 [0x87cbab70e2b471b7,0x848d4300397db7bb,0xc0300c398d46c8d4,0x7c98eb82c0305c31,0x122127c267c2926c,0x98c9163c9627c27c,0xcc66bc19ac9ec9c1,0x751e30e0b0d6fc61,0x3000c0e32b5752b5,0xb58b50b51e31e50e,0x6646641e53003550,0x10e565150e0355,0x39b31e50303000e5,0x9b54b9b4b53e09b,0x32b02b0e02b02d07,0x454b44b51e09b39b,0xe490e400b0e00b0,0x4b8594b5039e0500,0x4b2b374b0090e010,0xb334b830b4b732b,0x1334b8314b0e00e5,0x2e354b4b533003e3,0xf43c7b454b4b5300,0x4b5030351e0556c0,0x7002b02b2b1e04b5,0xb0b1e03d4000b0cd,0x9b310e060e052e00,0xb552e01c0d0f09b3,0x4551e09b39b30e59,0x1e053e00e46440e5,0x712b0e11e20e5655,0x2e14e2005c3222b1,0x110b10b14d1bd10b,0x61e135e164643003,0xe03030e07d51e16d,0x3e023231e1000e10,0x2b0dd07012212323,0x411e41e02b02b0e0,0xb0e00b041448c94,0x5016614e013e040,0x732b22b27303082e,0x3530e10b0e3930b3,0x3323230e050e39,0xf430031221232332,0x11030319499164e0,0x2b2b1e0166111e0,0xfd4000b0ed7002b,0x50e063e00b0b1e,0x11e22e02c0201e21,0xe19c14111e41e01e,0xe11e282e22e17e01,0xe81e11e52b1712b0,0xb10b100f18b10b11,0xc18b110e58b55110,0x53e11e5013104e1b,0x10f27b28b2e151e1,0x2154b4b510f282eb,0x8b2b274b2b4b7612,0x611e6154b4b57b88,0x4b5660b4bf0f4b0b,0x4b04b361661654b9,0x571e52e155151063,0xe58b50b5752b52b,0x6550e1350500e50b,0x11e582828828b28b,0xcc68b611e51e8122,0xe16610e58556166,0xb1712b12b1e15155,0x10b0b1e101f5d110,0x2e20e1611310100e,0x88b1e154b4b51e29,0xb53e1654b5d4b598,0x156e154b4]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7 := toC16 s44_d_7
theorem s44_n_7 : 14 = s44_d_7.length := rfl
def s44_d_8 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_8 : LevelN true s44_T 8 s44_d_8 := levelStep_fast (nl := 14) (nx := s44_x_7) (decHints s44_P 23 [0x7e0b9e2bab2b1e0b,0x1c0c6cdbbb0e0bcb,0xec9c8c3ceb2c5c]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 9 := lowSearch s44_B s44_l_8 (by decide +kernel)

def s45_T : Nat := 0x405feca0405feca0
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s45_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s45_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s45_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s45_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s45_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_5 : SliceProp true s45_R s45_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s45_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_6 : SliceProp true s45_R s45_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s45_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_7 : SliceProp true s45_R s45_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false) := mkSlice (w := 6) s45_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_8 : SliceProp true s45_R s45_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s45_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_9 : SliceProp true s45_R s45_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s45_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_10 : SliceProp true s45_R s45_T (0x33003300330033,4,[0,2,4],false) := mkSlice (w := 0) s45_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_11 : SliceProp true s45_R s45_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s45_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_12 : SliceProp true s45_R s45_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s45_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_13 : SliceProp true s45_R s45_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s45_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_14 : SliceProp true s45_R s45_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s45_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_15 : SliceProp true s45_R s45_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s45_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_16 : SliceProp true s45_R s45_T (0xf000f000f000f000,3,[0,1,4],false) := mkSlice (w := 12) s45_B s8_B s8_L (by decide +kernel)
def s45_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x2222222222222222,4,[2,3,4],false),(0x33003300330033,4,[0,2,4],false),(0x4444444444444444,4,[2,3,4],false),(0x505050505050505,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0x3030303030303030,4,[0,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0xf000f000f000f000,3,[0,1,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_16
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(8,[(0,0,1)]),(12,[(0,0,1)]),(9,[(0,1,2)]),(9,[(3,1,2)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(0,[(0,0,1)]),(10,[(0,0,1)]),(14,[(3,1,2)]),(1,[(1,0,2)]),(14,[(3,0,1)]),(1,[(3,0,2)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(0,1,2),(0,2,3)]),(0,[(0,0,1),(0,1,3)]),(1,[(2,2,3)]),(1,[(0,2,3)]),(0,[(1,2,3),(0,0,1)]),(0,[(3,2,3),(0,0,1)]),(8,[(3,0,1)]),(0,[(3,0,1)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(0,1,3)]),(0,[(2,1,3)])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[5,7,10,11,13,14,15,16,17,18,19,20,22,30],[0,1,2,3,4,6,8,9,12,21,23,24,25,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x40000000]
def s45_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x1000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 45 45 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[3,4,12,1,8,2,9,7,11,16,5,17,0,14,6,10],[18,19,26,20,15,45,39,21,23,46,48,49,24,56,22,47],[55,62,63,66,67,68,27,50,51,53,54,59,33,69,73,36],[100,52,57,58,60,64,65,35,70,81,82,83,84,86,91,92],[93,99,101,102,103,104,105,61,77,78,79,80,89,94,96,97],[98,41,106,107,29,28,71,72,74,31,32,75,85,87,90,25],[13,30,76,88,95,34,37,38,42,40,43,44,108]]
def s45_d_2 : List (List Nat) := [[w243,w286,w287]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_2 : LevelN true s45_T 2 s45_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 1 [0xb]) s45_cfg (LevelN_nil true s45_T 1) rfl rfl (by decide +kernel)
def s45_x_2 := toC16 s45_d_2
theorem s45_n_2 : 1 = s45_d_2.length := rfl
def s45_d_3 : List (List Nat) := [[w5,w42,w288,w73],[w286,w287,w3,w73],[w243,w0,w286,w42],[w243,w289,w0,w286],[w290,w287,w3,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_3 : LevelN true s45_T 3 s45_d_3 := levelStep_fast (nl := 1) (nx := s45_x_2) (decHints s45_P 5 [0xab0bab0bab]) s45_cfg s45_l_2 s45_n_2 rfl (by decide +kernel)
def s45_x_3 := toC16 s45_d_3
theorem s45_n_3 : 5 = s45_d_3.length := rfl
def s45_d_4 : List (List Nat) := [[w2,w287,w3,w129,w73],[w134,w2,w287,w3,w73],[w2,w42,w3,w288,w73],[w290,w2,w42,w3,w73],[w5,w1,w26,w288,w73],[w0,w42,w3,w291,w73],[w0,w292,w3,w291,w73],[w243,w0,w1,w26,w293],[w0,w286,w42,w3,w73],[w243,w0,w286,w1,w26],[w275,w287,w3,w73],[w289,w0,w286,w3,w73],[w243,w275,w0,w1,w293],[w243,w275,w0,w286,w1],[w294,w287,w3,w26,w73],[w0,w287,w3,w129,w73],[w134,w0,w287,w3,w73],[w0,w42,w242,w129,w73],[w134,w0,w42,w242,w73],[w0,w42,w3,w288,w73],[w0,w290,w42,w3,w73],[w161,w134,w0,w1,w242],[w295,w0,w1,w3,w73],[w295,w5,w1,w3,w73],[w2,w296,w3,w129,w73],[w134,w2,w296,w3,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 5) (nx := s45_x_3) (decHints s45_P 36 [0x54ceb7bab3ab8b6b,0xb0beb0e0b4c0b7b,0x7b20b7bfbeb91f5b,0xb8b0c0b6b5b0b6fb,0xcab0]) s45_cfg s45_l_3 s45_n_3 rfl (by decide +kernel)
def s45_x_4 := toC16 s45_d_4
theorem s45_n_4 : 26 = s45_d_4.length := rfl
def s45_d_5 : List (List Nat) := [[w2,w42,w3,w26,w73,w267],[w294,w2,w42,w3,w26,w73],[w2,w287,w3,w26,w73],[w0,w2,w42,w3,w129,w73],[w134,w0,w2,w42,w3,w73],[w2,w1,w3,w26,w288,w73],[w297,w2,w1,w3,w26,w73],[w298,w2,w1,w3,w26,w73],[w290,w2,w1,w3,w26,w73],[w25,w0,w3,w26,w73,w273],[w134,w25,w0,w3,w26,w73],[w275,w1,w3,w263,w73],[w0,w42,w3,w263,w73],[w0,w1,w3,w129,w263,w73],[w161,w0,w1,w3,w263,w73],[w0,w1,w3,w26,w291,w73],[w266,w0,w1,w3,w26,w73],[w0,w292,w3,w263,w73],[w0,w1,w3,w291,w263,w73],[w266,w0,w1,w3,w263,w73],[w0,w1,w3,w26,w73,w293],[w0,w286,w1,w3,w26,w73],[w275,w0,w42,w3,w73],[w275,w0,w1,w3,w73,w273],[w134,w275,w0,w1,w3,w73],[w289,w275,w0,w3,w73],[w275,w0,w1,w3,w73,w293],[w275,w0,w286,w1,w3,w73],[w294,w1,w3,w26,w73,w267],[w0,w42,w3,w26,w73,w267],[w294,w0,w42,w3,w26,w73],[w0,w287,w3,w26,w73],[w0,w42,w242,w26,w73],[w0,w42,w3,w129,w73],[w134,w0,w42,w3,w73],[w299,w0,w1,w26,w73],[w0,w1,w242,w129,w26,w73],[w0,w1,w242,w26,w73,w273],[w161,w0,w1,w242,w26,w73],[w134,w0,w1,w242,w26,w73],[w0,w1,w3,w26,w288,w73],[w0,w1,w3,w129,w73,w273],[w297,w0,w1,w3,w26,w73],[w0,w298,w1,w3,w26,w73],[w161,w134,w0,w1,w3,w73],[w0,w290,w1,w3,w26,w73],[w5,w42,w3,w129,w73],[w134,w5,w42,w3,w73],[w5,w1,w3,w129,w73,w273],[w161,w134,w5,w1,w3,w73],[w2,w296,w3,w26,w73],[w255,w2,w42,w3,w129,w73],[w134,w255,w2,w42,w3,w73],[w200,w2,w42,w3,w129,w73],[w200,w134,w2,w42,w3,w73],[w300,w2,w3,w26,w73,w163],[w134,w2,w42,w3,w73,w163],[w2,w42,w242,w3,w129,w73],[w134,w2,w42,w242,w3,w73],[w259,w2,w42,w3,w129,w73],[w259,w134,w2,w42,w3,w73],[w161,w134,w2,w1,w242,w3],[w295,w2,w1,w3,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 26) (nx := s45_x_4) (decHints s45_P 378 [0x8681e68680470467,0xb5b2b0b1b881b0e6,0xfb6b44c4abebab2,0x1ba3054c30c8b4eb,0x687286fb1a1b3031,0x98811292280bbc27,0x90b9890e89291e28,0xb9b27b9cc95b9988,0x9890e8123132cc29,0x2dc9dc95b998895b,0x23671326d7629b9b,0xc0e0b787889fcec1,0xb0b0b5b0e85c0b8e,0x29b7b89b287b91f5,0xb80e0b5c80b88bc,0xd87b91f5b5b82c0e,0x238d29b7b82c9b27,0xb0d90b7690b765b2,0x5b0d85c0b0e82e65,0xf9d2b5b2b0b78876,0x77661e5b662b5bc0,0x6b0b9d7c6c770b0b,0x6c1e0b770e0bad6b,0xf0b0e9bc99bd991d,0x62297c90b98bbcc0,0x326c1e95e2336699,0xc232b78c9cd72b0b,0x135ad0b0c7b8c0b7,0x530b0b9135769c7b,0xb6bbd1536798c9c1,0x9bb1d6b6b776b6b0,0xb98b8b98b6b98b0e,0xd2d1b1b68acac6b8,0xe41b6b8b4dd42dd,0xac9c8c1d97c6c1b]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_x_5 := toC16 s45_d_5
theorem s45_n_5 : 63 = s45_d_5.length := by decide +kernel
def s45_d_6 : List (List Nat) := [[w25,w2,w3,w26,w73],[w2,w1,w3,w263,w73],[w275,w2,w1,w3,w73],[w2,w1,w3,w26,w73,w267],[w294,w2,w1,w3,w26,w73],[w0,w2,w42,w3,w26,w73],[w0,w2,w1,w3,w129,w26,w73],[w0,w2,w1,w3,w26,w73,w273],[w161,w0,w2,w1,w3,w26,w73],[w134,w0,w2,w1,w3,w26,w73],[w25,w0,w3,w26,w73],[w0,w1,w3,w26,w263,w73],[w0,w1,w3,w263,w73],[w275,w0,w1,w3,w26,w73],[w275,w0,w1,w3,w73],[w0,w1,w3,w26,w73,w267],[w294,w0,w1,w3,w26,w73],[w0,w42,w3,w26,w73],[w0,w1,w37,w26,w73],[w0,w1,w242,w26,w73],[w0,w1,w3,w129,w26,w73],[w0,w1,w3,w26,w73,w273],[w161,w0,w1,w3,w26,w73],[w134,w0,w1,w3,w26,w73],[w5,w42,w3,w26,w73],[w5,w1,w3,w129,w26,w73],[w5,w1,w3,w26,w73,w273],[w161,w5,w1,w3,w26,w73],[w134,w5,w1,w3,w26,w73],[w2,w1,w3,w26,w73,w83],[w301,w2,w1,w3,w26,w73],[w2,w302,w3,w26,w73],[w2,w1,w3,w26,w73,w303],[w2,w1,w3,w26,w304,w73],[w236,w2,w3,w26,w73],[w255,w2,w42,w3,w26,w73],[w255,w2,w1,w3,w129,w26,w73],[w255,w2,w1,w3,w26,w73,w273],[w161,w255,w2,w1,w3,w26,w73],[w134,w255,w2,w1,w3,w26,w73],[w200,w2,w42,w3,w26,w73],[w200,w2,w1,w3,w129,w26,w73],[w200,w134,w2,w1,w3,w26,w73],[w2,w42,w3,w26,w73,w163],[w300,w2,w42,w3,w26,w73],[w2,w42,w242,w3,w26,w73],[w259,w2,w42,w3,w26,w73],[w2,w42,w3,w129,w73],[w134,w2,w42,w3,w73],[w2,w1,w3,w26,w73,w305],[w299,w2,w1,w3,w26,w73],[w2,w306,w3,w26,w73],[w2,w1,w3,w26,w73,w307],[w2,w1,w3,w26,w308,w73],[w2,w1,w242,w3,w129,w26,w73],[w2,w1,w242,w3,w26,w73,w273],[w161,w2,w1,w242,w3,w26,w73],[w134,w2,w1,w242,w3,w26,w73],[w259,w2,w1,w3,w129,w26,w73],[w259,w134,w2,w1,w3,w26,w73],[w2,w1,w3,w129,w73,w273],[w2,w309,w3,w26,w73],[w161,w134,w2,w1,w3,w73],[w2,w310,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 63) (nx := s45_x_5) (decHints s45_P 1556 [0x2e11ea46ea0e1a11,0x4b727274b74b5e16,0x1e81e13e026e11e,0x111e01e23e01e83e,0xe41e126e1be40e14,0x353133b0e1211e25,0xe3b21ba1ba8ab3b5,0x103b043b35353b50,0xa1b1ba3315552f31,0x52f120e140045335,0x664c68a77228eb11,0x8ab84480e08466aa,0x6868680e6772e6eb,0xfb2b5b2b0b770e68,0x51cb4041cc14b40c,0xdc001404b432fb51,0x13b6d1327651513c,0xec0db404b4231551,0xc404b42367155110,0x82b68677661710c1,0x7227e16118686886,0xbfc7b2b727222b72,0x8912c91e120e15c7,0x87672b962e87d90e,0x39353525a1f93e27,0xc0f99d90d98d1192,0xc4e81e12c1125e19,0xa1f2e2a1f2e25e86,0x7872b60b199ad97c,0xd0b115330b355267,0x112c91120e18c0bb,0xb0b3e22e89c0b0e8,0x2c12d0bac0b62f20,0xf0b20b1e21e8dd81,0xe81e125e1c1f0bb1,0x3d2e120e162f2e27,0x1f276768d1f883d1,0xe1f353525e1f1e2e,0x677613d1190b90b3,0xb990b533f1f3552,0x2f88113d0e122e1,0x2f2b6f1f1e2f1f28,0xc0b87d980e62b687,0x2b6776602f8d1f89,0x2b70b2b2b62b60e7,0xb2b72b7d0f2b2b7,0xe27272f0f90b9e0f,0xb2b762768e252251,0xe372b72b0b72b70,0x727290b90b01f2e2,0xb76276ae252251e2,0x2b72ba2f72b7d0f2,0xffded0e30b2e27,0x112f1cbcb7b0b10f,0xb0b76760e0b8d0b,0xb32320b20b0be0f,0xe90b0b4ded0b0b3,0xc993cfcb2f90b20f,0x2b960e97b22f191a,0x3232929fd9979767,0x82f190b1e920f939,0x20b0e30b2677610b,0xddbdb7b0b990b0b2,0x1f990bcd00f4e0b0,0x2b690e7961932f11,0xc2f0b0e92290e392,0xf9bc97b2d991c5c,0x3e611f1e910f1e9f,0x1e60e7667676e62b,0xfbb72b72b72b72b,0x59b50bcb40f9bb93,0xb6b30fbb6b76769b,0x9dbbb32bb234d32b,0x53c3c93c9bb50f0e,0x279767696999b59b,0x9b59db1e950f9323,0x9cbbb2332677659b,0xb521f990ebb0bdb9,0x23326690e79659b9,0xf98b1c1c91ccb0e9,0x5050112121f2e940,0x3b433b321ba1ba44,0xa1b1ba0550110505,0xe41120e150052332,0xb01ea1e11e066e11,0x1e21e01ea1b0e01,0xa1ba005150e1211e,0x1005050e033b321b,0x21ba1ba001151512,0x6ea1e11e05050323,0x21e4b5e162e11ea4,0x6692f68a681e4b1e,0x681e640045b778aa,0x14b441f31f86680e,0x6db4b431f1540505,0xb4681515504b43c8,0xb778a66a6841f404,0xe6868664480e0845,0x8cb51f1c60f51f81,0x4a2ba2e62ba660f6,0xe472b72b5da5d0ea,0x70f01b01b41b70f1,0x42b772ba5d1e6aa0,0x2baa1b0061f01b1b,0x6861f1e4aa5da4a6,0x2ba2b2bd0f2b5b68,0x740042b5b770e2ba,0x66890f80f75b2b0e,0xe05b42b5ba2b2ba8,0x75b772b2b77445b0,0xffb1e4b0fa0f2b7,0x31f1e430f6b1d6be,0x1b441b3e46b51f6b,0x6e01da0f1d80f7e4,0xf0c48b8b443e0d2f,0xf8b41f40f8b99f0,0x61f470f4bc4948b6,0x1513b0e29b0f990f,0x30303b21ba1ba445,0xa15513b3b03033b4,0x30330aa4b0e1b4,0x422441e201f22443,0x1e61e06677261ea4,0xe01ea1b0e01b01ea,0x5151221e072721,0xe033b343b21ba1ba,0xba00515122003030,0xe030302234341ba1,0xfd2340303480fed1,0x2b771f00f9cd72b,0x71f4090f10f23433,0xf3bb0f2b74da0f9,0x81f041e04b0450f2,0x61e01e62b61ea03b,0x1b0e01b01ea63b3b,0xb02b3b3b2b1e01ea,0x2e043b81f03b1e04,0x1ea3b71f21f11f3b,0x1ea1e61e01e62b6,0xe2b1e01ea1b0e01b,0x1e01]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_x_6 := toC16 s45_d_6
theorem s45_n_6 : 64 = s45_d_6.length := by decide +kernel
def s45_d_7 : List (List Nat) := [[w0,w2,w1,w3,w26,w73],[w0,w1,w3,w26,w73],[w5,w1,w3,w26,w73],[w74,w2,w1,w3,w26,w73],[w66,w2,w1,w3,w26,w73],[w255,w2,w1,w3,w26,w73],[w200,w2,w1,w3,w26,w73],[w2,w42,w3,w26,w73],[w2,w1,w37,w3,w26,w73],[w38,w2,w1,w3,w26,w73],[w2,w1,w242,w3,w26,w73],[w259,w2,w1,w3,w26,w73],[w2,w1,w3,w129,w26,w73],[w2,w1,w3,w26,w73,w273],[w161,w2,w1,w3,w26,w73],[w134,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 64) (nx := s45_x_6) (decHints s45_P 893 [0xa111b11b1b1e10e3,0x41101eb01e1353ab,0xe5150c0e1fb0e14c,0x10e5155353e35510,0x61e3635510e510e5,0x22e32376768767cc,0x42f71fcec6ddc1e3,0xd8d17d2c13535c81,0xb1e342f3c0f19d10,0x72b72b42f72b76c2,0xc8cbd1e3ad2e37c3,0x61e35e53531e5ac9,0xd5e37676e2f7672d,0xb0e15053dc1fb1fd,0xe5213130e1a11b11,0x2e502f0e1d1f0e10,0x4e4003e43e505e51,0x1e050504041e2400,0xe072fa001b01b1b,0xe0d0f0e00e520303,0x66e502e512e5e0f0,0x1e21e046463e0464,0x1b11b1b1e15151e0,0xe1213130e1f0fa11,0x5519e515e5410100,0x8686886801f68686,0x51510f00ffded5e2,0x3130e1a11b11b0e1,0xe515e5410100e121,0x86812f686862e516,0xf23b3b2e283b3b68,0xccca66a22f3b3b20,0xf601f40042d62b66,0x2fa0e1b2ba2ba612,0xf2b32f400411fa8,0x77450f04040f42b3,0xe37c323541454144,0x7a41b7a41e240042,0x374744700441e31b,0x92f0e421f0e41e30,0x5051e04043e301e3,0xfa001b01b1b1e010,0xe041f0e01e30331,0x21e03e34b774b51f,0x374b74b3e01e31e,0x12521227721e06e3,0xb7a6e22e3ad32352,0xb732f2b1e31b7a21,0x4232372b72bf2f72,0xd60f3328e3420202,0x253b5213b80f70f5,0x323a21b3b1b7a3b1,0x7720e34203b0243b,0xb1e323b3b2e23e32,0xb3b2b03f72b730f2,0x3b3b90f2e322e373,0xcb4dcbbddc1e4a0f,0xed400454145414dd,0xa41b4a2e4cb20fcb,0x437e40040f0e41b4,0xd90f4d60f4004342,0x4b0044b0f2e00e44,0xb1f3c998c6d4b44,0xe050103c3b3bfd1e,0xb3b4b3e044b44b50,0x1b0e01b071f0a043,0x2093b3b5d1e01b0,0xb045e0b0f0030e03,0xb1b4a3b1453b5413,0x42433b3443ba41b3,0xcddb9cec1e40e00e,0x3b3b00f4004c1fdb,0x443b3b0e4003e4db,0xe044cd3b3b70f400,0xb1e0105050e081f1,0x30e013fa001b01b1,0xfc4b444b42e02030,0x1c10f1e03d1c99ac,0x61f044b44b1c22f,0xf1e044b44b2e050f,0x81f3e09a0f980]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
def s45_x_7 := toC16 s45_d_7
theorem s45_n_7 : 16 = s45_d_7.length := rfl
def s45_d_8 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_8 : LevelN true s45_T 8 s45_d_8 := levelStep_fast (nl := 16) (nx := s45_x_7) (decHints s45_P 33 [0x5fb4c533ebab1e1b,0xb6d2e1b5dc5cc50c,0xd32c35c3fc3ec5e1,0x9d0d8d7]) s45_cfg s45_l_7 s45_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 9 := lowSearch s45_B s45_l_8 (by decide +kernel)

def s46_T : Nat := 0xbfa0a0a0bfa0a0a0
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,28,30),(2,1,5),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s46_B s19_B s19_L (by decide +kernel)
def s46_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[5,7,13,15,21,23,24,25,26,27,28,29,31],[0,1,2,3,4,6,8,9,10,11,12,14,16,17,18,19,20,22,30])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000]
def s46_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x40000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0]]
def s46_d_4 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 1 [0x0]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 5 := lowSearch s46_B s46_l_4 (by decide +kernel)

def s47_T : Nat := 0xc0ffeeaac0ffeeaa
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,26,30),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s47_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_1 : SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s47_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_2 : SliceProp true s47_R s47_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s47_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_3 : SliceProp true s47_R s47_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s47_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_4 : SliceProp true s47_R s47_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s47_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_5 : SliceProp true s47_R s47_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s47_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_6 : SliceProp true s47_R s47_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s47_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_7 : SliceProp true s47_R s47_T (0x505050505050505,4,[1,3,4],false) := mkSlice (w := 0) s47_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_8 : SliceProp true s47_R s47_T (0x3030303030303030,3,[0,3,4],false) := mkSlice (w := 4) s47_B s9_B s9_L (by decide +kernel)
def s47_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x4444444444444444,4,[2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x505050505050505,4,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_8
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(1,0,3)])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,16,17,18,19,20,21,22,23,30,31],[0,2,4,6,8,12,24,25,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x40000000,0x80000000]
def s47_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x1000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 10 10 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0,2,3,10,5,4,1,7,9,11,12,8,13,6,14]]
def s47_d_3 : List (List Nat) := [[w42,w3,w129,w178]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_3 : LevelN true s47_T 3 s47_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 0 []) s47_cfg (LevelN_nil true s47_T 2) rfl rfl (by decide +kernel)
def s47_x_3 := toC16 s47_d_3
theorem s47_n_3 : 1 = s47_d_3.length := rfl
def s47_d_4 : List (List Nat) := [[w42,w3,w26,w73,w178],[w1,w3,w129,w26,w178],[w161,w1,w3,w26,w178],[w2,w42,w3,w129,w73],[w1,w3,w26,w311,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_4 : LevelN true s47_T 4 s47_d_4 := levelStep_fast (nl := 1) (nx := s47_x_3) (decHints s47_P 2 [0xe3]) s47_cfg s47_l_3 s47_n_3 rfl (by decide +kernel)
def s47_x_4 := toC16 s47_d_4
theorem s47_n_4 : 5 = s47_d_4.length := rfl
def s47_d_5 : List (List Nat) := [[w1,w3,w26,w73,w178],[w2,w42,w3,w26,w73],[w2,w1,w3,w129,w26,w73],[w161,w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 5) (nx := s47_x_4) (decHints s47_P 37 [0xb22a98787874344,0xb0b2b55110b2b434,0xa06601b923b51]) s47_cfg s47_l_4 s47_n_4 rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 4 = s47_d_5.length := rfl
def s47_d_6 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 4) (nx := s47_x_5) (decHints s47_P 27 [0x1e00e233e21e01e1,0xa62e062e05e19106,0x51b5]) s47_cfg s47_l_5 s47_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 0xf5e5a000f5e5a
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s48_B s37_B s37_L (by decide +kernel)
def s48_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[1,3,4,6,9,10,11,12,14,16,17,18,19],[0,2,5,7,8,13,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [0x2,0x8,0x10,0x40,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000]
def s48_QM : List Nat := [0x1,0x4,0x20,0x80,0x100,0x2000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0]]
def s48_d_7 : List (List Nat) := [[w2,w1,w3,w26,w73]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_7 : LevelN true s48_T 7 s48_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 2 [0x22fe0]) s48_cfg (LevelN_nil true s48_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 8 := lowSearch s48_B s48_l_7 (by decide +kernel)

def stop_T : Nat := 0x500055ff76fc66cc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0x3333333333333333,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x3030303030303030,7,[0,3,4,5],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,7,[1,3,4,5],false) := mkSlice (w := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffffffff,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,3,4,5],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x2222222222222222,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf000f000f000f00,6,[0,1,4,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x3300330033003300,6,[0,2,4,5],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xff000000ff000000,6,[0,1,2,5],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xcccccccccccccccc,5,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,4,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xf0f00000f0f,5,[0,1,3,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xf0f00000f0f0,5,[0,1,3,5],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x5050505050505050,5,[1,3,4,5],false) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x55005500550055,5,[1,2,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,2,4,5],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,4,5],false) := mkSlice (w := 12) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x3333333300000000,4,[0,2,3,4],true) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true) := mkSlice (w := 6) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[0,2,3,5],true) := mkSlice (w := 18) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x5555000055550000,4,[1,2,3,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x303000003030,4,[0,3,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x3000300030003000,4,[0,4,5],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[1,3,5],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xa0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xf0000000f000000,4,[0,1,5],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xff000000,4,[0,1,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x202020202020202,4,[3,4,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xf0f0000,4,[0,1,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xaaaa0000,4,[1,2,3],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x1010101010101010,4,[3,4,5],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x2020202020202020,4,[3,4,5],false) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xf0f,4,[0,1,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf000f000,4,[0,1,4],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xf0000000f00,4,[0,1,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xf0000000f000,4,[0,1,5],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffff0000ffff0000,9,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0x3333333333333333,9,[0,2,3,4,5],false),(0xff00ff00ff00ff00,8,[0,1,2,4,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0x3030303030303030,7,[0,3,4,5],false),(0xa0a0a0a0a0a0a0a0,7,[1,3,4,5],false),(0xffffffff,6,[0,1,2,3,4],false),(0xa0a0a0a0a0a0a0a,6,[1,3,4,5],false),(0x2222222222222222,6,[2,3,4,5],false),(0xf000f000f000f00,6,[0,1,4,5],false),(0x3300330033003300,6,[0,2,4,5],false),(0xff000000ff000000,6,[0,1,2,5],false),(0xcccccccccccccccc,5,[0,2,3,4,5],true),(0xffff0000,5,[0,1,2,3],false),(0x5500550055005500,5,[1,2,4,5],false),(0xf0f00000f0f,5,[0,1,3,5],false),(0x303030303030303,5,[0,3,4,5],false),(0xf0f00000f0f0,5,[0,1,3,5],false),(0xff00ff00,5,[0,1,2,4],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0x5050505050505050,5,[1,3,4,5],false),(0x3333000033330000,5,[0,2,3,5],false),(0xaaaa0000aaaa0000,5,[1,2,3,5],false),(0x1111111111111111,5,[2,3,4,5],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0x55005500550055,5,[1,2,4,5],false),(0xaa00aa00aa00aa,5,[1,2,4,5],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf000f000f000f000,5,[0,1,4,5],false),(0x3333333300000000,4,[0,2,3,4],true),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true),(0xcccc0000cccc0000,4,[0,2,3,5],true),(0x5555000055550000,4,[1,2,3,5],false),(0xcccccccc00000000,4,[0,2,3,4],true),(0x300030003000300,4,[0,4,5],false),(0x303000003030,4,[0,3,5],false),(0x3000300030003000,4,[0,4,5],false),(0xa0a00000a0a0,4,[1,3,5],false),(0xa0a0a0a0,4,[1,3,4],false),(0xf0000000f000000,4,[0,1,5],false),(0xff000000,4,[0,1,2],false),(0x202020202020202,4,[3,4,5],false),(0xf0f0000,4,[0,1,3],false),(0xaaaa0000,4,[1,2,3],false),(0x1010101010101010,4,[3,4,5],false),(0x2020202020202020,4,[3,4,5],false),(0xf0f,4,[0,1,3],false),(0xf000f000,4,[0,1,4],false),(0xf0000000f00,4,[0,1,5],false),(0xf0000000f000,4,[0,1,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(2,[(0,0,2)]),(0,[(0,0,3),(3,5,2)]),(2,[(0,0,2),(3,5,1)]),(3,[(3,0,2),(1,1,4)]),(0,[(0,0,3)]),(1,[(0,0,2),(3,5,3)]),(3,[(3,0,3)]),(2,[(0,0,2),(3,5,3)]),(3,[(3,0,3),(1,1,4)]),(3,[(1,0,4)]),(2,[(0,0,2),(1,5,4)]),(3,[(1,0,4),(1,1,4)]),(5,[(1,0,4)]),(4,[(1,2,4),(1,0,4)]),(8,[(1,1,3),(1,0,3)]),(5,[(0,1,3),(1,0,4)]),(0,[(0,0,3),(1,5,4),(1,1,4)]),(28,[(1,0,3)]),(0,[(0,0,3),(1,5,4)]),(1,[(0,0,2),(1,5,4)]),(4,[(1,2,4)]),(2,[(0,0,2),(3,5,4)]),(0,[(1,1,4)]),(17,[(1,0,3)]),(1,[(0,0,2),(1,1,4)]),(3,[(1,1,4)]),(4,[(1,0,4)]),(0,[(0,0,3),(1,1,4)]),(12,[(1,1,3)]),(29,[(1,0,3)]),(40,[(1,0,2)]),(1,[(0,0,2)]),(43,[(3,0,2)]),(49,[(0,0,2)]),(51,[(1,1,2)]),(5,[(0,1,3)]),(38,[(0,0,1)]),(28,[(0,1,2)]),(10,[(2,0,3),(3,1,2)]),(4,[(3,2,3)]),(13,[(3,0,2)]),(13,[(1,0,3)]),(12,[(1,1,3),(1,0,3)]),(5,[(2,0,4),(3,2,4)]),(3,[(1,0,1),(2,5,4)]),(26,[(3,1,3)]),(5,[(0,1,3),(3,2,4)]),(5,[(0,2,4),(3,1,3)]),(5,[(3,1,3),(3,2,4)]),(4,[(1,0,4),(2,5,2)]),(8,[(1,1,3)]),(26,[(0,1,3)]),(5,[(0,1,3),(0,3,4),(1,0,4)]),(26,[(0,1,2)]),(3,[(1,0,1),(2,5,4),(1,1,4)]),(5,[(0,3,4),(1,0,4)]),(5,[(2,3,4),(1,0,4)]),(24,[(0,0,2)]),(13,[(3,0,3)]),(52,[(1,1,2)]),(2,[(0,0,2),(0,2,4),(3,3,4)]),(2,[(0,0,2),(0,2,4),(1,3,4)]),(2,[(0,2,4),(0,0,2)]),(1,[(0,2,4),(0,0,2)]),(0,[(0,3,4),(0,0,3)]),(0,[(3,0,3)]),(2,[(3,0,2)]),(0,[(3,0,3),(1,1,4)]),(2,[(0,0,4)]),(0,[(0,0,4),(1,5,1)]),(0,[(0,0,4),(3,5,2)]),(2,[(0,0,4),(3,5,1)]),(0,[(0,0,4)]),(2,[(2,0,4)]),(0,[(2,0,4)]),(1,[(1,1,4)]),(8,[(1,0,3)]),(10,[(1,0,3)]),(41,[(1,0,2)]),(46,[(1,0,1)]),(2,[(0,0,4),(0,1,3),(3,3,4)]),(2,[(0,0,4),(3,3,4)]),(2,[(0,0,4),(1,3,4)]),(0,[(2,0,1),(1,5,4),(1,1,4)]),(2,[(0,1,3),(0,2,4),(3,3,4)]),(2,[(0,2,4),(3,3,4)]),(2,[(0,2,4),(1,3,4)]),(0,[(3,1,3),(1,5,4),(1,1,4)]),(2,[(0,2,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4)]),(2,[(2,2,4)]),(0,[(2,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,9,10,13,14,18,19,20,21,22,23,25,26,28,29,30,32,33,34,35,36,37,38,39,40,42,44,46,60,62],[0,1,4,5,8,11,12,15,16,17,24,27,31,41,43,45,47,48,49,50,51,52,53,54,55,56,57,58,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000000,0x4000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x800,0x1000,0x8000,0x10000,0x20000,0x1000000,0x8000000,0x80000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 146 146 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[21,5,43,9,13,16,26,28,41,11,70,3,17,34,30,4],[86,12,65,47,32,35,50,14,37,27,8,38,45,83,15,18],[23,2,46,40,7,51,19,87,6,33,0,39,81,78,1,49],[42,79,68,63,75,76,64,10,85,69,94,29,61,77,102,56],[80,147,82,57,146,164,173,150,104,105,53,149,156,157,159,162],[108,109,71,152,155,158,166,168,67,44,148,163,167,169,170,191],[24,89,151,153,154,160,165,175,186,60,161,172,174,176,180,181],[197,198,130,55,62,120,129,128,141,177,178,189,196,205,207,213],[220,222,20,115,144,90,171,66,179,182,183,184,185,188,190,212],[219,224,227,95,58,72,74,117,118,126,143,145,107,98,25,187],[192,193,194,195,199,200,206,208,209,216,217,223,225,226,52,54],[22,59,36,119,121,91,110,93,201,202,203,204,210,211,214,215],[112,218,221,131,136,140,88,31,229,230,231,232,233,234,235,236],[238,239,241,242,243,245,246,247,248,249,250,251,116,122,124,142],[84,125,127,48,96,97,99,100,101,106,111,113,114,132,133,137],[103,228,237,240,134,135,244,138,139,73,92,123]]
def stop_d_3 : List (List Nat) := [[w312,w313,w314,w315],[w312,w242,w314,w316]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w2,w313,w314,w315,w317],[w2,w242,w314,w316,w317],[w318,w313,w26,w319,w317],[w301,w313,w314,w319,w317],[w301,w320,w314,w319,w317],[w312,w321,w73,w322,w317],[w312,w3,w323,w73,w322],[w312,w324,w73,w322,w317],[w312,w3,w325,w73,w322],[w312,w242,w314,w73,w322],[w243,w312,w314,w73,w322],[w312,w3,w326,w73,w322],[w320,w314,w73,w322,w317],[w74,w242,w314,w315,w327],[w328,w74,w242,w26,w317],[w312,w329,w3,w73,w317],[w312,w313,w314,w73,w319],[w312,w313,w26,w315,w317],[w312,w74,w242,w314,w315],[w312,w242,w26,w316,w317],[w312,w3,w314,w73,w316],[w74,w313,w314,w315,w317],[w74,w242,w314,w316,w317],[w330,w74,w242,w314,w317],[w330,w2,w331,w26,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 12 [0xf60f860f0e90f5b8,0x60f8cc90f60]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 25 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w2,w242,w314,w73,w322,w317],[w243,w2,w314,w73,w322,w317],[w312,w3,w332,w73,w319,w317],[w312,w3,w333,w73,w319,w317],[w312,w2,w242,w26,w315,w317],[w2,w313,w314,w73,w319,w317],[w74,w2,w242,w314,w315,w317],[w2,w3,w314,w73,w316,w317],[w74,w334,w314,w73,w319,w317],[w301,w1,w313,w335,w26,w319],[w336,w301,w1,w313,w26,w319],[w301,w1,w313,w26,w319,w317],[w301,w313,w26,w319,w317],[w337,w301,w313,w26,w319],[w301,w1,w338,w313,w319],[w301,w1,w313,w26,w319,w339],[w340,w301,w1,w313,w26,w319],[w341,w74,w318,w26,w319,w317],[w341,w301,w74,w314,w319,w317],[w342,w301,w74,w26,w319],[w301,w320,w26,w319,w317],[w343,w301,w74,w314,w319,w317],[w312,w3,w344,w73,w322,w317],[w345,w312,w3,w73,w322,w317],[w312,w3,w314,w73,w319,w322],[w346,w312,w3,w73,w322,w317],[w347,w312,w3,w73,w322,w317],[w312,w37,w3,w73,w322,w317],[w38,w312,w3,w73,w322,w317],[w312,w242,w26,w73,w322,w317],[w243,w312,w26,w73,w322,w317],[w312,w3,w129,w73,w322,w317],[w134,w312,w3,w73,w322,w317],[w312,w3,w333,w73,w322,w317],[w312,w3,w314,w73,w322,w317],[w312,w3,w314,w73,w322],[w74,w242,w333,w73,w322,w317],[w74,w242,w314,w73,w322,w317],[w243,w74,w314,w73,w322,w317],[w312,w1,w3,w344,w73,w322],[w312,w3,w314,w73,w319,w327],[w348,w74,w3,w73,w317,w327],[w74,w3,w325,w73,w319,w327],[w74,w242,w314,w73,w319,w327],[w74,w242,w26,w315,w317,w327],[w243,w74,w314,w73,w319,w327],[w74,w3,w326,w73,w319,w327],[w349,w74,w3,w73,w319,w317],[w74,w321,w73,w319,w317,w327],[w74,w3,w323,w73,w319,w327],[w74,w3,w314,w315,w73,w327],[w350,w74,w3,w314,w73,w327],[w74,w324,w73,w319,w317,w327],[w328,w74,w3,w26,w73,w317],[w312,w351,w3,w73,w319,w317],[w312,w74,w324,w73,w319,w317],[w348,w312,w74,w3,w73,w317],[w312,w74,w3,w325,w73,w319],[w312,w313,w26,w73,w319,w317],[w312,w74,w242,w314,w73,w319],[w312,w74,w242,w26,w315,w317],[w243,w312,w74,w314,w73,w319],[w312,w74,w3,w326,w73,w319],[w312,w352,w3,w73,w319,w317],[w312,w74,w321,w73,w319,w317],[w312,w74,w3,w323,w73,w319],[w312,w74,w3,w314,w315,w73],[w350,w312,w74,w3,w314,w73],[w312,w3,w26,w73,w316,w317],[w74,w353,w314,w73,w319,w317],[w301,w74,w242,w314,w319,w317],[w243,w301,w74,w314,w319,w317],[w74,w313,w314,w73,w319,w317],[w74,w242,w314,w315,w317],[w74,w242,w314,w354,w319,w317],[w74,w320,w314,w73,w319,w317],[w355,w243,w74,w314,w319,w317],[w74,w3,w314,w73,w316,w317],[w356,w2,w242,w26,w315,w317],[w2,w331,w26,w315,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 205 [0xf2b90f90f52f520,0x62f2c2c60f3b82b6,0xa4f8bab8c62f5d8c,0xb2c5bf1f5b1e2c5d,0x5b7d2e8bcc01f5b5,0x5b5b62f62f1e8c3e,0x8c5bab5c1e5b8c8c,0x1f2cf1f5ba4f8c5d,0xb5b62f62f8b8bcc0,0x2c5b5ba7f8b1e5b8,0xbddc0fdddd8b8b1e,0xad81f72f2cc0f8b8,0xf7c11f91f92fa82f,0xc8ada11f91faa021,0xf5b11fa1fcc91f2,0xfe0f31fdb0da8afd,0x16fada4dba2f2831,0x2f40a2f616fad31f,0xf5b92fdb0df2f908,0x28a0f91f41f02f41,0x11fa0fb2f02fb7f8,0xb1f81f072f40021f,0x1f2bbb1fb2f3ba0f,0xf12f41f01f7cc0f0,0xa0f31f2c1f88cc12,0x22f0e288cccc2c2c,0xfcc3bcc5ba1fc0f2,0x2ce0fe0f82cc1fb1,0x32f2c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w2,w331,w26,w354,w319,w317],[w2,w242,w357,w26,w315,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 3 [0xe0f82c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 82 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w2,w242,w26,w73,w322,w317],[w2,w3,w314,w73,w322,w317],[w31,w3,w26,w73,w319,w317,w327],[w2,w3,w314,w73,w319,w327],[w312,w3,w26,w73,w319,w317,w358],[w31,w312,w3,w26,w73,w319,w317],[w312,w3,w26,w73,w319,w359,w317],[w312,w2,w242,w26,w73,w319,w317],[w243,w312,w2,w26,w73,w319,w317],[w312,w2,w3,w26,w315,w73,w317],[w350,w312,w2,w3,w26,w73,w317],[w74,w2,w242,w314,w73,w319,w317],[w243,w74,w2,w314,w73,w319,w317],[w74,w2,w3,w314,w315,w73,w317],[w350,w74,w2,w3,w314,w73,w317],[w74,w334,w26,w73,w319,w317],[w102,w74,w314,w73,w319,w317],[w301,w1,w313,w26,w319],[w341,w74,w360,w1,w26,w319],[w341,w301,w74,w1,w26,w319,w317],[w341,w301,w74,w26,w319,w317],[w337,w341,w301,w74,w26,w319],[w301,w74,w1,w361,w3,w26,w319],[w301,w74,w361,w3,w26,w319],[w343,w301,w74,w26,w319,w317],[w301,w74,w3,w26,w319,w317,w362],[w301,w74,w318,w3,w26,w319,w317],[w301,w74,w3,w314,w319,w317],[w312,w3,w26,w73,w319,w322,w317],[w74,w3,w344,w73,w322,w317],[w74,w3,w333,w73,w319,w322,w317],[w74,w3,w314,w73,w319,w322,w317],[w312,w3,w26,w73,w322,w317],[w74,w37,w3,w73,w322,w317],[w74,w3,w333,w73,w322,w317],[w74,w3,w314,w73,w322,w317],[w74,w1,w3,w344,w73,w322,w317],[w337,w74,w3,w344,w73,w322],[w74,w1,w3,w344,w73,w319,w327],[w363,w74,w1,w3,w344,w73,w319],[w74,w1,w3,w344,w73,w322,w327],[w363,w74,w1,w3,w344,w73,w322],[w74,w1,w242,w344,w73,w322],[w243,w74,w1,w344,w73,w322],[w74,w1,w3,w333,w73,w322,w317],[w337,w74,w3,w333,w73,w319,w322],[w364,w74,w1,w3,w333,w73,w322],[w74,w1,w3,w333,w73,w319,w327],[w363,w74,w1,w3,w333,w73,w319],[w74,w1,w242,w333,w73,w319,w322],[w74,w365,w366,w3,w73,w319],[w367,w74,w3,w314,w73,w317],[w312,w3,w26,w73,w319,w317,w327],[w74,w37,w3,w73,w319,w317,w327],[w38,w74,w3,w73,w319,w317,w327],[w74,w242,w26,w73,w319,w317,w327],[w243,w74,w26,w73,w319,w317,w327],[w74,w3,w129,w73,w319,w317,w327],[w134,w74,w3,w73,w319,w317,w327],[w74,w3,w344,w73,w319,w317,w327],[w345,w74,w3,w73,w319,w317,w327],[w74,w3,w314,w73,w319,w317,w327],[w74,w3,w314,w73,w319,w327],[w347,w74,w3,w73,w319,w317,w327],[w74,w3,w332,w73,w319,w317,w327],[w74,w3,w26,w315,w73,w317,w327],[w350,w74,w3,w26,w73,w317,w327],[w347,w312,w74,w3,w73,w319,w317],[w312,w74,w37,w3,w73,w319,w317],[w38,w312,w74,w3,w73,w319,w317],[w312,w74,w242,w26,w73,w319,w317],[w243,w312,w74,w26,w73,w319,w317],[w312,w74,w3,w129,w73,w319,w317],[w134,w312,w74,w3,w73,w319,w317],[w312,w74,w3,w344,w73,w319,w317],[w345,w312,w74,w3,w73,w319,w317],[w312,w74,w3,w314,w73,w319,w317],[w312,w74,w3,w314,w73,w319],[w312,w74,w3,w26,w315,w73,w317],[w350,w312,w74,w3,w26,w73,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 82) (nx := stop_x_5) (decHints stop_P 771 [0xc2ed87c887c7d1e2,0xa9c9c2ed20c0ced0,0x9b60f90f9b9b09ba,0x3c3caa69a4ad009b,0x43c9b9b2b3caec2b,0xcdb30f439094630f,0xf309c50dc0f9c550,0xf50c056cc0f0c552,0xfec81f82b90f2b72,0x3b2b82f3b2c8ec60,0xb0d8b3b9b3b2c81f,0xd1d2cdbdb3e8b1d8,0xdbdb2c2c1d92f1dd,0xa8a92f1ddbdbbbbb,0xbdbcccc0edb85b4e,0xc5cab8cab8cab8cd,0xb8cab8c8cab8c8c5,0xb11f8b91f8bab8ca,0xba1f21f8bac5d5d8,0xe8c5da2fac5b31f8,0xd5bac5b41ff2f5b0,0xcabacabacac5dac5,0xeab8c0eab8c8caca,0x8ccc21fac0edd8c4,0xd5b8b8b5da4f8bab,0x7ddd5b5b2c2ca1f7,0x2f5bdd2cccdd0e2c,0xa0f5b5b7d7d2c7d0,0xd4e8bb2f5b0e8bcc,0x5b5b31f8b5b8b8b7,0x7f8bdddd5b5b8bdd,0x66abab28eab5b5ba,0xb1f8b8b7d8b0e25b,0x2c8b1e2c8b5b8b8b,0xb8bcc12f5b5b8b8b,0xc02f62f2a8b5bcc8,0x2fa0f0e26a25b8bc,0xea7c0eacccc2c7c1,0x1f90c7fc7f1e25b2,0x20bda832f30f22fc,0xad0208280c1fa00a,0x32f041e04422fd0,0x3f3bb4f4afdad40,0xc2f13fb0f6600c4f,0xa22fd4ff3fe3f23f,0xb8b67b03fa43f33f,0xba00b0f8b001e8b3,0x5bbba0d80d0dd1fb,0x442c2c5b8b5b8b8b,0xfd4fa0e0aa00ad1f,0x5bad1fe4fd1fd1,0xbc4f0ea992c2cfda,0xa43f33f0ea000ea3,0xada5ba05ff4f5b,0xfd4415f4fda4cccc,0xdfd5b2bd0fd5b8fd,0xd9af082005b25b8f,0xba4f26f15f1baaff,0x5bbaf28822885b25,0xdaf4e85b2288caf2,0x30f0bd400bd91b90,0xb3b36f8c6b2e4f84,0x22bbbb00a2abbaa3,0xf020e0bd0229900,0xbbbb0ea23b3babbd,0x8b630fd2f96001e2,0x25f8bdb0d0ddb46f,0xfdb7c04f7d8b8b84,0xb0d842f8b8b25b35,0xad7c456feaf27ca8,0x6fd0ffd66ffda16f,0xadd2fa26fad986f7,0x2f04fd2f6ead0ffd,0xd0fd0f53f14fada4,0x4a30fa26fad9a63f,0xf03b14f35f51fd0f,0x7c53f61f662c296,0x3f40ad7fa6f922c,0x4e7fb0f40db0d0d9,0x225bdb813f40f7f8,0xd8b6f24fc2f08fdb,0x3f402934f23fdb80,0x4049f3f40c6f7c4e,0xd6f9d0ffafc1f30f,0xf404922f4028f18f,0xad2fd0fad2f33f30,0x3f32f4ea4d0f4a44,0xb44f45f34f24faa4,0xfb6f38f2c2b7f003,0x44f22c03b6945]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w74,w97,w314,w73,w319,w317],[w74,w3,w314,w83,w319,w317],[w301,w74,w3,w314,w73,w319,w317],[w74,w242,w314,w73,w319,w317],[w243,w74,w314,w73,w319,w317],[w355,w74,w3,w314,w73,w319,w317],[w74,w3,w314,w315,w73,w317],[w350,w74,w3,w314,w73,w317],[w74,w3,w314,w354,w73,w319,w317],[w368,w74,w3,w314,w73,w319,w317],[w356,w2,w242,w26,w73,w319,w317],[w243,w356,w2,w26,w73,w319,w317],[w356,w2,w3,w26,w315,w73,w317],[w350,w356,w2,w3,w26,w73,w317],[w2,w331,w26,w73,w319,w317],[w369,w2,w242,w26,w315,w317],[w369,w2,w242,w26,w354,w319,w317],[w2,w242,w357,w26,w73,w319,w317],[w243,w2,w357,w26,w73,w319,w317],[w2,w3,w357,w26,w315,w73,w317],[w350,w2,w3,w357,w26,w73,w317],[w370,w2,w242,w26,w315,w317],[w2,w242,w314,w26,w315,w317],[w2,w242,w314,w26,w354,w319,w317],[w355,w243,w2,w314,w26,w319,w317],[w371,w2,w242,w26,w315,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 82) (nx := stop_x_5) (decHints stop_P 320 [0xbbaabb0ea88bb40f,0xb0e0d82cabb48fbb,0xf7c7caa0d0d58fb,0xdd0f8e25b0ea2a21,0xf6fe6f2cc07c9bb1,0x287c1d68fcccc2ca,0xbdb24f04f2f4fe6f,0x20edb8221d1d2bbd,0x8fdbdb254f2255f2,0x205ff6f28821ebb7,0xd85b264f2234f42f,0xbcca64f0d0d220e0,0x4fcc2007f3b3bccb,0x2255f20ebb45f1,0x20bf020e02c2cc22,0xcc58f440022cc2cc,0xb5b44f53fcc23b7c,0x2c4254f2cc001e25,0x5f7ddbcc1bf2cc40,0x61f065f51f08b0d6,0x7f88f2c9c9c73f7d,0xfe1f2bf27f88f2c1,0x17f2ce0f0c2b2be1,0x65f22e0f0c0c2c2c,0xe8e0f2c0e8552f85,0x7f3bf82c2c82b2b1,0x8b0d75f7ddb80c2,0xc2b82b61f075f51f,0x82b75f2b22b0c2b2,0x82b2b8e0f2b2b98f,0xe0f8e0f2b82c2b2b,0xccc0c2255f281f8,0x52f252b2b0ecc2cc,0x54f4bf222b2b2e25,0xc2be0f2b82b64f52,0x2ba8f22b22b0c2bc,0x22b22b2bcc2b222b,0x2b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 106 = stop_d_6.length := by decide +kernel
def stop_d_7 : List (List Nat) := [[w102,w2,w26,w73,w319,w317],[w341,w301,w2,w1,w26,w319],[w301,w2,w3,w26,w319,w317],[w2,w3,w26,w73,w319,w322,w317],[w2,w3,w26,w73,w322,w317],[w2,w366,w3,w26,w73,w319],[w367,w2,w3,w26,w73,w317],[w2,w3,w26,w73,w319,w317,w327],[w312,w2,w3,w26,w73,w319,w317],[w74,w2,w3,w314,w73,w319,w317],[w102,w74,w26,w73,w319,w317],[w102,w74,w1,w344,w73,w319],[w341,w301,w74,w1,w26,w319],[w301,w74,w1,w3,w26,w319,w372],[w301,w74,w360,w1,w3,w26,w319],[w301,w74,w3,w26,w319,w317],[w301,w74,w1,w3,w344,w319],[w74,w3,w26,w73,w319,w322,w317],[w74,w3,w26,w73,w322,w317],[w74,w1,w3,w344,w73,w319,w322],[w74,w1,w3,w344,w73,w322],[w74,w1,w3,w333,w73,w319,w322],[w74,w366,w3,w26,w73,w319],[w367,w74,w3,w26,w73,w317],[w367,w74,w1,w3,w344,w73],[w74,w3,w26,w73,w319,w317,w327],[w312,w74,w3,w26,w73,w319,w317],[w74,w3,w344,w73,w319,w317],[w74,w3,w314,w73,w319,w317],[w74,w3,w344,w373,w73,w319],[w374,w2,w26,w73,w319,w317],[w375,w2,w26,w73,w319,w317],[w356,w2,w3,w26,w73,w319,w317],[w369,w2,w242,w26,w73,w319,w317],[w369,w2,w3,w26,w315,w73,w317],[w350,w369,w2,w3,w26,w73,w317],[w369,w2,w3,w26,w354,w73,w319,w317],[w368,w369,w2,w3,w26,w73,w319,w317],[w2,w3,w357,w26,w73,w319,w317],[w370,w2,w242,w26,w73,w319,w317],[w370,w2,w3,w26,w315,w73,w317],[w370,w350,w2,w3,w26,w73,w317],[w376,w2,w3,w314,w73,w319,w317],[w2,w242,w314,w26,w73,w319,w317],[w243,w2,w314,w26,w73,w319,w317],[w371,w2,w3,w314,w73,w319,w317],[w355,w2,w3,w314,w26,w73,w319,w317],[w2,w3,w314,w26,w315,w73,w317],[w350,w2,w3,w314,w26,w73,w317],[w2,w3,w314,w26,w354,w73,w319,w317],[w368,w2,w3,w314,w26,w73,w319,w317],[w371,w2,w242,w26,w73,w319,w317],[w371,w243,w2,w26,w73,w319,w317],[w371,w2,w3,w26,w315,w73,w317],[w371,w350,w2,w3,w26,w73,w317]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 106) (nx := stop_x_6) (decHints stop_P 2403 [0xbcdbbc1c6bc1c8bc,0xbc1c1cbc1c1cbcdb,0x3f61cbc1cbc8bc1c,0x8686868640f86db8,0xcdb8db1cdb1c8686,0x1c8db40fdb40fdb1,0x8fe4c0ebc1e1c81e,0xcac5c0c5c0c5c1c1,0xc8c5c8c5c8c8c5c8,0xd4d5d4d0e0c4d3e0,0xc0c4d0c4d60c2265,0xc0c4d0c20c0c4d0,0x64d0c4d0c20c0c4d,0x10f7c62e2f67c60c,0x20c4d7c67c6267c6,0xc4d0c4d0c4d0c20c,0xe6210f210f1e20,0xb03434040e063b1e,0xc9cbc09b9b0823b9,0x39393b93b3e09cb,0x59b50c09b9b009b,0xb63b66c3c3c6c606,0x3b63b6bd3b008d63,0x3b63b7b60e03bbd6,0x828edd1f800bbc4f,0x9bd1f89b9bd1fd1f,0x3b0c4fbd020289b,0xcedbd09b060fbd3b,0xb29b9bed20c9b9b0,0x3b3c3c66c669b6c9,0xb1e31e53e0eb6eb6,0x3c53c03c03ceb3ce,0xe51e036c36c333c5,0x633509fe31e51e33,0x63b61e53e0eb6eb6,0x1e51eeb3e51e03b,0xc7b3c6f1f8d1e51e,0xec2b3c94943c43c3,0x3c01f3ca9c3c9cbc,0xb9b2b3c49493c93c,0xc3c63c63c653c3c2,0xc9cbc447b9930f43,0x37b0c550c9449bc9,0x30f7b6636c6c66c3,0xf82f7b630f67b30f,0xaa446611f91faa92,0x9b60f9b0ea93c9a9,0xdbbbbaa3c01f3caa,0xf070f22a9a9aa9a1,0xfe1f70fa70fa0a70,0xf0e402caa1f21fe1,0xddbbbbb8b44a2f31,0x8b1ddbdb40fdbdb1,0xb8bdb8bdbf2f8bdb,0x640f7b40f8bdb8bd,0xb67b7b67b7b67b7b,0xdb5b40f7b67b67bb,0xbbdb5bbb40fdb40f,0x40fdb41f40f40fdb,0xbccddddccbb40fdb,0x6b6b0e6dd5bdd5bb,0xe6bfb6b6bfb2e6b7,0x71b71b71b1e6b5b3,0xb771b771bfb71bfb,0xacdb5ddb5e71b771,0xac2e785bdb5b5bdb,0xac0e5c8ac5d80e6b,0x8cacac8c02fb8fac,0x5d8c8c5d8c8cac8b,0x8c5d5dabac8cac8c,0x8c8cab8c8cab8cab,0xca0fab8cabac8cab,0xb8f5c0e8c8b5c8b5,0x2f8bac5d5d8b5b5c,0xd5bac5b12f8bb1fb,0x4eab24eabac5dac5,0x5b5bcb1cb1abab8c,0xacab5dacac5b6ab6,0xb7ac5b5cab5cab5c,0xeab8ccbabcb7cb7a,0x124eaba0facabac3,0x6abab8c0eabcb1cb,0xab66abab22fc1fab,0xbab7ac5dab0e5cab,0x2ac228cab77ab0ec,0x5b32f8b8bb1f5b3e,0xcc210f10f225b10f,0x3f5bb4f5b2cc5b5b,0x7b10f7b8b67b8b60,0x67b67b267b7b610f,0xb28b10f225b10f7b,0x25b28b5b8b5b25b8,0x210f2b0f10f10f0e,0xac5bac0ecb0e610f,0xe7ac5bacac5bac5b,0x71b71b2ac5b278c1,0x771b771b771b771b,0x37f37fac771b771b,0xac1e721e5b23e7ac,0x7bbb0ecb2ac37f27,0x3f7b2e06007b203b,0xddb0bb8b0220bb1,0xbd1e0c2f0e020ddb,0xe3f404946d23f0,0x6968d460601e2022,0x6bd7bbd7b8b67b8b,0x8d7b60e07b7b67b2,0xbbd00d4fbbf3f7b6,0x8b85fed8b22eded8,0x28b85f8b85f8b85f,0xbd033fbdbd020ed,0xdedbd0bd043fbdbd,0x48d2ed2ed2eded2e,0x1b770070779668d,0xf0fdc2f0e4f5e01b,0x828015f405f40f4,0xb20c8f6bc8f6b088,0xe1bcb2cb202202e1,0x71b771b771b71b70,0x5b0e0771b771b01b,0xd5b225b01e705b88,0xf5b077046ffdd2ff,0x7085b85b04f82825,0x7725b25b0e1b70,0x23f35f1e01b01b77,0x6f966f956f42f33f,0xcdfbcd5bf86f5b77,0x8c0b1e1b7075b7fb,0x67b61b1b36f8c36f,0x603b07b8b6bb867b,0xbb88bb1e07b2622,0x904001e21e014f,0x22e02828221e0bb,0x6bb866002ce08dde,0x67b2622603b07b8b,0x828221e0bb07b67b,0x53f2e0208bb8bb2,0xb1b0b9e07001e21e,0x771b71b71b1e01b0,0x771b001b001b771b,0x1e01e23e01e8771b,0xbf1f0e7b1e01e828,0x63f67b7b67b8d7b7,0x7fd7fa6f96f63f7b,0xf08ff7f0ddb0ddbe,0xd6fac6f34fab6f24,0x28f4d6f4946d18fa,0xd63f4e625b25b45f,0xf49930fdb0d0ddb8,0x4007b5b225ba4444,0xe7b30f0e7b660996,0x663f67b7bf3f13f0,0x8ff6fe6f48f38f7b,0x7f64fa78f54f55f6,0x2e86617f65f44fa0,0x5b2e29006d005b,0xe054fa24fa0e0c2f,0xe01e81e01e828081,0xe41e2021e04e422,0xdaa41f1dbb27fbba,0xb0f6bf275f2a9aa6,0x34fa53f0a43fe3f0,0xdbb1da07f64fac6f,0x8fbb22d8f1dbb1d1,0xabb1dbb1d0bbbb0e,0x3e42d005bf8f225b,0x9f229f019f2209f0,0xe70e07003e70e423,0x1e822e8084e07007,0x1e20e422e00e41e0,0x6bcebbc1e00e40e0,0xebbc1e33e50bc0bc,0x3b61e31e53e0ebbc,0x51e31e01e31e53b6,0xbc6bc8bcbc331e53,0x1cbc1c1cbcdbbcdb,0x1cbc8bc8bc1cbc1c,0x68686861d86db7b6,0xdb8db1cdb1c86868,0x81e1c8dbadbadb1c,0x99a93c7b0ebc1e1c,0xc550c66bc9c9cbc6,0xa67b7b6944934430,0x7bf49f7b70f7b70f,0xc2b2b6669f59fada,0xcbc7d7d8bf73f7db,0xc550c49fdbdb7d1,0x7c7d7d7c8859c9c5,0x73f73f0e82b2b80e,0x1f7c89f87c79f87c,0x1f0eeb883b2be1fe,0xf3b359f0051f1c85,0xc0c2c0e57c0c352,0x83b2b2e3b51f3b3b,0x9bf3b7c3b8879f7c,0x93b3b59b552f2c7c,0xfeb0ceb2c1c9b9b9,0xc69f0061f1c1c61,0xb3b7c61f3b3b0c55,0xc0c7c2c7c7c3b9b9,0x93b89f690c595961,0x7b62c1cecabf7c2c,0xf7ba67b7b69a969,0xcbbf99f9cbc9cbc7,0x99439930c550c3c3,0x6b9fa9f3c3c9b9b4,0x2bbc2b73fbc7c2b6,0x2b0e52b2b99f2bdb,0x2b2be1fe1f2b4d2b,0xbecec2b82b2b7c7d,0x1f1e2bc9f82b73f2,0x2b8ebeb2b3b2b2be,0x552b98f3b2ba9f00,0xe3b2b3b51f3b3b2b,0xb9b3b2b2bc9f2b80,0xb99b959590e9b2b3,0xf009b1cebeb9b7c9,0xb0c2b9b0e59b9bb9,0x3b3b9b7c61f991e3,0xc6c4300e9b2b2b9b,0x4349b32203c1e433,0x221f87d87d449b04,0x1d21dbc1dbc22d8f,0xc550c2b2b1d1d2bb,0xbdb22dbdb59c9c50,0x2e9f22d9f22db2b2,0xb2bb1c9c1c9cdbdb,0xec22e8f2a1f88b88,0x54d0cf9f0e520cec,0xcec0d220d0d59c9c,0x6c44a3c0d0d220de,0x5449b2b44ec2b2e4,0x3b51fcc20cf9ff8f,0x1c0009f031f3b51f,0x2b22d9f2bbeb1ceb,0xc0ccc0e520c30030,0xcc2cbf02002b3e00,0x3b61f440059b552f,0x1c2219f2a2f3b61f,0x550c9b9b22eb1ceb,0x29f2cc09b9b0e00c,0x402b40c54540ce9f,0x2b82bcc39fdbf2cc,0xb2b22bbc2b1dbc7d,0xdbdb2b4d2b2b0e52,0x2b1d2becec222b2b,0x1e2b0af22b2bdb2b,0xc8ec9cecec9c2bdb,0xdec2b55ec2ec8be,0xdecec222b0eec0d,0x3b3b2bec0d2b2bec,0x2b02b1cebeb2b51f,0xbbb1e02b552ba8f0,0x2b09b1e00e2b0af2,0x3b9b49b454540e9b,0x29b1cebeb9b61f3b,0x1e00c2b9b0e59b9b,0xe9b009b2b2b2244]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 55 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w102,w2,w1,w26,w73,w319],[w301,w2,w1,w3,w26,w319],[w2,w1,w3,w26,w73,w319,w322],[w367,w2,w1,w3,w26,w73,w319],[w74,w2,w3,w26,w73,w319,w317],[w74,w2,w1,w3,w344,w73,w319],[w102,w74,w1,w26,w73,w319],[w301,w74,w1,w3,w26,w319],[w74,w1,w3,w26,w73,w319,w322],[w367,w74,w1,w3,w26,w73,w319],[w74,w3,w26,w73,w319,w317],[w74,w1,w3,w344,w73,w319],[w31,w3,w26,w73,w319,w317],[w2,w377,w3,w26,w73,w319],[w374,w2,w1,w26,w73,w319],[w378,w2,w1,w3,w26,w73,w319],[w379,w2,w3,w26,w73,w319,w317],[w2,w1,w3,w380,w26,w73,w319],[w381,w2,w3,w26,w73,w319,w317],[w369,w2,w3,w26,w73,w319,w317],[w370,w2,w3,w26,w73,w319,w317],[w2,w3,w344,w26,w73,w319,w317],[w376,w2,w3,w26,w73,w319,w317],[w2,w3,w314,w26,w73,w319,w317],[w371,w2,w3,w26,w73,w319,w317],[w2,w3,w344,w26,w373,w73,w319],[w2,w3,w26,w373,w73,w319],[w376,w2,w1,w3,w344,w73,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 55) (nx := stop_x_7) (decHints stop_P 2254 [0xdc47faedc0e1dc11,0x4c1e6b5e1fb6e11e,0xc90f83fbc4cbc57f,0xc57f4c5e6b1c83fb,0xc0c4c0e1cb1157f4,0x4c95f4c4c60f4c64,0x14d4c4d4c7cbcb4c,0x74f74f4c1e167fae,0x6f1fe2f67cbcb64c,0x4c74fcbcb4c4de2f,0xe1cb7cb774f4c74f,0xb10b10b108e193fa,0x77f5c5c604b10b14,0xb077f677f671b1b6,0x68d08d6c0f01f8d9,0x1b78d9b6c68d9b6c,0xf5c25c71f71f5c1b,0xd5cdca5f09b5c071,0x1b71b73d5cdc9b3,0xbf4b73b1b701b3b7,0x3b0b1b4b70b1b4be,0xbfc9b4c71f09b9b0,0x14b310b1e1fc24c9,0xb5f336c30b0b114b,0x3d3dc36c6c1e372f,0x30b30b34b3dc33d3,0xde153fc3fc0e34b,0xb0eb5c5c61e134e1,0x81f3b5f331e501b1,0x51e33e501b1b01e3,0x81c60e42e301e31e,0xf1c7b8b9c69c9c7b,0x569d57b24d60e990,0xf7b7b30f1f4d7b7b,0x681f37b07b6c0f01,0x692f7b7b682f7b7b,0xe49920f9bb6bb97b,0xd926297b66d2d990,0xd97b6097b66d9006,0xf4420fbb6d97b66,0x8020f82850f20f82,0x2450f2820f820f08,0x491fa3b4043b02d4,0xf050f2250f02d4a,0xb740e0b0e9250f25,0x4b71b76b1b776b41,0xcb7cb1b4b071b4b7,0x7447071b3b771b77,0xf76b6b4471b00f,0x1b74b701b6b6b71b,0xf71ecb71b4b04b07,0x6b0071b00f701b00,0x7c4cb40747746b48,0x6b7cd6b03b43b3b4,0xb6b886bcb7c6b0cd,0xe0b8c7cbcb7006b3,0x6bcd1fb1cb3bcb00,0xcd6bcdcd0efb6bcd,0xd6bcd47f6bcd6b6b,0x61e6b7e1fb3e16bc,0x83f611f83f6ac65d,0xb21f2e6b47f6b83f,0x61cb15dac5dac1e6,0xf5c5ca1fac6ace2f,0x780fcbcbfbf7ac95,0x67f9e1a2fac31fac,0x7cbcb68b5c5c61e1,0xf7e2fe2f6f2fe2f6,0xc5cac5c95fcbcb95,0x167fcb7cb41f75ca,0xc5c601109e193f9e,0xd08d62671b1b68b5,0x68d08d6a0f02f8d8,0xba5f78d8d968d8d9,0x5c71f71f5c93f1b1,0xda5f0bb5c071f5c2,0xf7fb5ccda5ffb5cc,0xfb2f7093f1b71b71,0x2f4b793f1b701bb1,0x3f0b1b4b70b1b4b1,0xfcb2ac71f02200b9,0x90101e1cb2ac71,0xb0cd0491e0c1fb5f,0xb1b4b4b00cd0fb0f,0xcb0e04b00b0b01b0,0xe106e10ce120cb0,0x62601b1b08b5c5c6,0xbbb2e022f0b5f002,0x2e025c25c22001b1,0x1b32f1e01b01b2,0xfbb20fbb7b2e01b,0x50f27b2d6d2d11f2,0x7ba0f02f0f2f50f2,0xbb03f7bb4f7b22f0,0x50f20fbb20f4420f,0x20f0bbbb020fbb22,0x2d42450f2bb20fbb,0xd413f2d2d404b0f0,0xf050f2250f02d42,0x6b4784f1e4250f25,0x74b7021f6b71af8,0x41f5bcbc5fcb74b,0xb486b32f07b1fb2f,0xcb4084f4c2f84f46,0xb084f4b0f84f45b4,0xcbc5f6b0cd6b8cd6,0xc5f006b86b1af86b,0x2cb00e0bc5f2cbcb,0x929f0f6d2d8989cb,0x4bb6d96d9093b97c,0x880a3f828a3f1d84,0xd4040424281d81d0,0xf0a3f22a3f042d42,0x16dae10e92a3f2a3,0x671b1b61c5c5c65e,0x1b736c96c6d34d55,0x2af5c552af1c5c1b,0x301b31b5573eb5c3,0xdc0cfaedc1e13553,0x4c1e6b5e1fb6e11e,0x3afbc23f3af34c55,0x1355336b6b31e6b3,0xc1b110b0b1b10b1e,0x1bdc1b6c1b70e1b6,0xc1b0e1dc1b3d1b3d,0x1b4b31b1bfc5fc54,0xe11bde14b30b1b0b,0x1e1b1c5c5c60e103,0x5221e1b31e032556,0x31b1e51b300325c5,0x33b0e3550e31b1b3,0x23feb339c39c9c1e,0x50e350e300e340e3,0x50909009696992e3,0x51e096962e393959,0x1e31e51eeb1e33e,0x9e19331e5351e31e,0x1b5e10b1b0b0e10b,0x1b6c1b85c5c606e1,0x7c6261e1b71b6c0e,0xd1bdc1b03b63b3b0,0x7c81e1b3d1bdc1b3,0xb0e103b5c085c85c,0xb0e1bfc1bfc1b4c1,0xe1b0b1b4b1b4b1b0,0xb860e303b3b01b75,0x407b63b3b9c69ce,0x93b3b1e57c63b3b4,0x6966c3b7b6996c1e,0x93395963b9097b69,0xb0083b9697b63939,0x83ebeb38eb557c8e,0xa30030552eb9beb,0x9b57c37c553b309b,0xc7b81c67b7b60e95,0x6e3f1c7b8b9c69c9,0xc4d6f3f7b4647b7b,0xc96c7b364d7b5657,0x9697b696960e9396,0xe97b66d9696966d,0xfb3f8ad8a997b66d,0xf3b883bb3f87c8d4,0x3bad7c7ca8b3f8b3,0x33f3badaada3baad,0x4f7ce4f3b43f7c7c,0xc1c3c7b7b60e97cf,0xb7b3c1cec9c3c9ce,0x2b4d3c05f7b43c47,0x696964e94d2b53c5,0x6969696966d9697b,0x3fecadeca6d1e97b,0xb3bb3fec2bec15fb,0x2baec3c3cec3b9b9,0xc3ca3b9b9b3bad2b,0xb46f9b9bd2f3bad3,0x1eeb0e92b3c3c2b3,0xb0f03b0333b390e3,0x31e3b1e31e50e044,0xe504409c3eb39c0e,0x350e30331eeb1e33,0xe3434545442e350e,0x4331e5351e340402,0x9c01c0e090907b0,0xe4001e5200e3009c,0xebeb86c02d0446c1,0x33b5520044003b,0x552204403b9b3ba3,0xeb9beb1c30032eb,0x425f03434433454,0xe459b5232550304,0xa7ba9a7ba1dbbbba,0xda2d4413f2d91fa9,0xfa0a70f070f22a2,0x1c1d9cbb1ca70fa7,0x204f1dbb44bb9cbb,0xbb1d0bbbb035fbb2,0x2524da2d42fabb1d,0x46c46c2d304d56f5,0x25f02d4042420e43,0x266f04442fa2d0e4,0xe4214f286f076f2,0x1c3c7ba93c9a7b3c,0x42fa1cec9c3c9cec,0x4d2b53c52b4d3c2d,0xa442da1dececa4e4,0x9b9b070f2b2ba2d,0x1dec44bb70f3c3ca,0xb9b063fec2bec53f,0x42b42ec3c3cec09,0x96f02d1e442fa404,0x2b3c3c2b0a6f9b9b,0x337370e31eeb0e4,0x1e51e70e044c2f07,0xeb044033eb3eb4e3,0xe36c43303e33e51e,0x54540400e350e350,0xbeb77e31e52e3434,0xf72d7442d700fe,0x3700f300f55700f7,0xf1ceb1ceb1ceb447,0x73ebeb34afeb554a,0xd554d30434547474,0x70355336c46c2d34,0xe0b6b006b40041e0,0x7740e0b5cbcb5fc0,0xbcb51e36bebeb6b4,0x43e36b4eb6b1e35c,0x556bcb56b7e354cb,0x1e30e0b5e3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 28 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w74,w2,w1,w3,w26,w73,w319],[w74,w1,w3,w26,w73,w319],[w31,w1,w3,w26,w73,w319],[w379,w2,w1,w3,w26,w73,w319],[w381,w2,w1,w3,w26,w73,w319],[w2,w3,w26,w73,w319,w317],[w2,w1,w3,w344,w26,w73,w319],[w376,w2,w1,w3,w26,w73,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 28) (nx := stop_x_8) (decHints stop_P 591 [0x6c0e1f0f16c10e0b,0xfdc113d13d3d1e1,0xc1fcfc1e10b4b0b9,0x1f1f0e160f80f11f,0xe4b10e4b14b01f0e,0xb3e0b4b4b10e4b10,0xe4b10e4b14b4b0b4,0xb1efb4b4b10e4b10,0xff0f9f0f9cb91e0,0x1e0bfb0bf0ff0f9c,0xb80f0b5efb80ffb,0xfcb80f1e0b72f2e,0x15affb141f0f1cb8,0xfcb10b4b0b81f6b,0x91f192f182f80f18,0x4cb41e0b6bfbfb6b,0xff0f411ff0f4f0f,0xb80f6b1e0b5af0bf,0xfb6bfb6b80ffb6bf,0x1e0b21f2e0b80f0b,0xb5e4bcb80fcb80f,0x1e0b1efb5e4b0b4b,0xf9a1f87f9d5f9cb9,0xfbd5ffb1e0b87f87,0xcbd5fcbd5f5e0b5e,0x31f97f116c14b14b,0xd13d3d1e16c6c1e1,0xb10b0e1a2fdc113,0x6af1fc1fc0e1f2f1,0xfb4b4b19e4b19e4b,0x97f34d959791b91e,0xb6af2efb397f941f,0x553301b31b5575ef,0xe1e5f16c14b14b3,0xe1dc13d13d0e16c,0xc1fc0e102f10b10b,0xb16e4b19e4b7af1f,0x97c9791b91efb2e4,0x3be5f9a0fe5f9e5f,0xb71b75efb7af2efb,0xf3b7c7c3b1b71b71,0x2d11fc0f6d9c9cc3,0x6d41f1e9da1f6d2d,0xf6db1f6db2f6da0f,0x9d9c9d9d9c2d9cc3,0x3f9cc3f9cc3f9d9c,0xd12f1e9d9cc3f9cc,0x2d32f2d22f2dc1f2,0x6b4700f40e6c7e9d,0x4b3174b7136bebeb,0xb72e0b21f0b72f0b,0xeb6b3700f300fcbc,0xfb4fd3fd3f6c36b4,0xbd3f36cd3f6c403,0x412fd3f34d4cb41e,0x3dc6b3debdc33d3f,0xb6bcbf5f6b1e0b3d,0xbb0f0b36beb3f5fe,0xf5f5fc3fccbf5f30,0x35cb30b0bb0f8e0b,0x4f06c4104b74b017,0x73d0dc6b6c494f79,0x6f70bb0f0bdc6b3d,0xe0b06f0fccbfccb0,0xb6b700f6b4700f40,0x700f000fcbcb73e0,0x4cb41e0b6b4bb6b0,0xb094f4c1f94f494f,0x6fbb6bcb06f6b1e0,0xbb0f2e0b06bbb6b0,0xcb2cb02e0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 8 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w1,w3,w26,w73,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 8) (nx := stop_x_9) (decHints stop_P 41 [0xb60f90f1e3d1e6c,0x4b01f1efcf1f4b0b,0xefc1e6c1e3d4bc0f,0x1e3d0e6c72f6c6c1,0xb81f1efc1e3d3efc,0x1efc0b82f0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0x500055ff76fc66cc
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 15]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 50) (p2 := 62) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127841__k13

theorem PEqualNP.Outside.V_meta_127841__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764702078735509196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764702078735509196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127841__k13.upper, PEqualNP.Outside.V_meta_127841__k13.lower⟩
