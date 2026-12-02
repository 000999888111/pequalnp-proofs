import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128893__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0x7070707070707070
def w4 : Nat := 0x2a2a2a2a2a2a2a2a
def w5 : Nat := 0x8888888888888888
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0xc0c0c0c0c0c0c0c0
def w8 : Nat := 0x3030303030303030
def w9 : Nat := 0xeeeeeeeeeeeeeeee
def w10 : Nat := 0xfcfcfcfcfcfcfcfc
def w11 : Nat := 0x4c4c4c4c4c4c4c4c
def w12 : Nat := 0x4444444444444444
def w13 : Nat := 0xa0a0a0a0a0a0a0a0
def w14 : Nat := 0x5050505050505050
def w15 : Nat := 0xa0a0a0a0a0a0a0a
def w16 : Nat := 0xf4f4f4f4f4f4f4f4
def w17 : Nat := 0xc8c8c8c8c8c8c8c8
def w18 : Nat := 0xfafafafafafafafa
def w19 : Nat := 0xc0c0c0c0c0c0c0c
def w20 : Nat := 0xff00ff00ff00ff00
def w21 : Nat := 0x5c5c5c5c5c5c5c5c
def w22 : Nat := 0xfff0fff0fff0fff0
def w23 : Nat := 0x5f505f505f505f50
def w24 : Nat := 0xf000f000f000f00
def w25 : Nat := 0xacacacacacacacac
def w26 : Nat := 0xafa0afa0afa0afa0
def w27 : Nat := 0xccc0ccc0ccc0ccc
def w28 : Nat := 0xafaaafaaafaaafaa
def w29 : Nat := 0xf000f000f000f000
def w30 : Nat := 0xff30ff30ff30ff30
def w31 : Nat := 0xf0c0f0c0f0c0f0c0
def w32 : Nat := 0xcf00cf00cf00cf00
def w33 : Nat := 0xf0c0f0c0f0c0f0c
def w34 : Nat := 0xfcccfcccfcccfccc
def w35 : Nat := 0xccc0ccc0ccc0ccc0
def w36 : Nat := 0x3330333033303330
def w37 : Nat := 0xf000f000f000f0
def w38 : Nat := 0xcc00cc00cc00cc00
def w39 : Nat := 0xffccffccffccffcc
def w40 : Nat := 0xcc00cc00cc00cc
def w41 : Nat := 0x3300330033003300
def w42 : Nat := 0x30f030f030f030f0
def w43 : Nat := 0xbbaabbaabbaabbaa
def w44 : Nat := 0xff44ff44ff44ff44
def w45 : Nat := 0xcc88cc88cc88cc88
def w46 : Nat := 0xbb00bb00bb00bb00
def w47 : Nat := 0x3322332233223322
def w48 : Nat := 0xeeaaeeaaeeaaeeaa
def w49 : Nat := 0x22aa22aa22aa22aa
def w50 : Nat := 0xaa88aa88aa88aa88
def w51 : Nat := 0x5544554455445544
def w52 : Nat := 0xaa00aa00aa00aa00
def w53 : Nat := 0xffaaffaaffaaffaa
def w54 : Nat := 0xaa00aa00aa00aa
def w55 : Nat := 0x5500550055005500
def w56 : Nat := 0xffff0000ffff0000
def w57 : Nat := 0xc0ccccc0c0ccccc
def w58 : Nat := 0xccccc0c0ccccc0c0
def w59 : Nat := 0xf3a23322f3a23322
def w60 : Nat := 0xf0a0f0a0f0a0f0a
def w61 : Nat := 0xffaa0000ffaa0000
def w62 : Nat := 0x33223f2a33223f2a
def w63 : Nat := 0xf0f00000f0f0000
def w64 : Nat := 0xf2f2f2f2f2f2f2f2
def w65 : Nat := 0xf2f20000f2f20000
def w66 : Nat := 0xd0d00000d0d0000
def w67 : Nat := 0xfdfdf0f0fdfdf0f0
def w68 : Nat := 0xdddd0000dddd0000
def w69 : Nat := 0x808cccc0808cccc
def w70 : Nat := 0xf5f50000f5f50000
def w71 : Nat := 0xf0f00000f0f0
def w72 : Nat := 0xc8c8c0c0c8c8c0c0
def w73 : Nat := 0xfafaf0f0fafaf0f0
def w74 : Nat := 0xf3f0f3f0f3f0f3f0
def w75 : Nat := 0xf3f00000f3f00000
def w76 : Nat := 0xc0f00000c0f0000
def w77 : Nat := 0xfcfff0f0fcfff0f0
def w78 : Nat := 0xccff0000ccff0000
def w79 : Nat := 0xc00cccc0c00cccc
def w80 : Nat := 0xf0ff0000f0ff0000
def w81 : Nat := 0xccc0c0c0ccc0c0c0
def w82 : Nat := 0xfff0f0f0fff0f0f0
def w83 : Nat := 0x7700770077007700
def w84 : Nat := 0xcccc0000cccc
def w85 : Nat := 0x5f005f005f005f00
def w86 : Nat := 0xf0f00000f0f00000
def w87 : Nat := 0xfffff0f0fffff0f0
def w88 : Nat := 0xff005500ff005500
def w89 : Nat := 0x8a8a8a8a8a8a8a8a
def w90 : Nat := 0xffff3030ffff3030
def w91 : Nat := 0xcfcf0000cfcf0000
def w92 : Nat := 0xaaaa8888aaaa8888
def w93 : Nat := 0xf0f0c0c0f0f0c0c0
def w94 : Nat := 0xf0f0c0c0f0f0c0c
def w95 : Nat := 0xff00cc00ff00cc00
def w96 : Nat := 0xaaa0aaa0aaa0aaa
def w97 : Nat := 0xa0aaaaa0a0aaaaa
def w98 : Nat := 0xfcfcccccfcfccccc
def w99 : Nat := 0xf00ff000f00ff00
def w100 : Nat := 0xaaaaa0a0aaaaa0a0
def w101 : Nat := 0x3333303033333030
def w102 : Nat := 0xff00f000ff00f000
def w103 : Nat := 0xaaaa00aaaaaa00aa
def w104 : Nat := 0xaaaa0000aaaa0000
def w105 : Nat := 0xaaaa0000aaaa
def w106 : Nat := 0xcccc0000cccc0000
def w107 : Nat := 0xffffccccffffcccc
def w108 : Nat := 0x3333000033330000
def w109 : Nat := 0xff000000ff000000
def w110 : Nat := 0xff000000ff00
def w111 : Nat := 0xaaffaaffaaaaaaaa
def w112 : Nat := 0xf0f3c0ccf0f0c0c0
def w113 : Nat := 0xffffffff00000000
def w114 : Nat := 0xf2f3c8ccf2f2c8c8
def w115 : Nat := 0xf0f3c0ccf0f3c0cc
def w116 : Nat := 0xf3f3ccccf0f0c0c0
def w117 : Nat := 0xf300ccf0f3c0cc
def w118 : Nat := 0xff00ccf0ffc0cc
def w119 : Nat := 0xf3f3ffff00000000
def w120 : Nat := 0x3300cc3333cccc
def w121 : Nat := 0xf000c0f0f0c0c0
def w122 : Nat := 0xff00cc00000000
def w123 : Nat := 0xff00ccff00cc00
def w124 : Nat := 0xf0f3f0fff0f0f0f0
def w125 : Nat := 0xf2f3fafff2f2fafa
def w126 : Nat := 0xf0c0f000f0c0f00
def w127 : Nat := 0xf3f3fffff0f0f0f0
def w128 : Nat := 0xc0c00000c0c0000
def w129 : Nat := 0xa0f0a0f0f0f0f0f0
def w130 : Nat := 0x5f0f4c0c0f0f0c0c
def w131 : Nat := 0xffffcccc00000000
def w132 : Nat := 0xaaff88ccffffcccc
def w133 : Nat := 0x5f0f5d0c0f0f0c0c
def w134 : Nat := 0xf0f0f0f050005000
def w135 : Nat := 0xffffcccc55004400
def w136 : Nat := 0xf0f0f3f350005100
def w137 : Nat := 0xf0f0c0cafff8ccc
def w138 : Nat := 0x55f355f355005500
def w139 : Nat := 0xaaf3aaf3aa00aa00
def w140 : Nat := 0xffffff00ff00ff00
def w141 : Nat := 0xf000f0f0f0f0f0
def w142 : Nat := 0xff00ccffffcccc
def w143 : Nat := 0xf0f0f0f0f000f000
def w144 : Nat := 0xffffccccff00cc00
def w145 : Nat := 0xff000000ff0000
def w146 : Nat := 0xffccffccff00ff00
def w147 : Nat := 0xff0fff0c0f0f0c0c
def w148 : Nat := 0xf0f0f3f3f000f300
def w149 : Nat := 0xff0fcc0c0f0f0c0c
def w150 : Nat := 0xf0f0c0c0fff0ccc
def w151 : Nat := 0xa0f0b0f0f0f0f0f0
def w152 : Nat := 0xf0f0d0c050005000
def w153 : Nat := 0xfff0ffc0ff00ff00
def w154 : Nat := 0xf003f00ff00ff00
def w155 : Nat := 0xf030f0f0f0f0f0
def w156 : Nat := 0xf0f0f0c0f000f000
def w157 : Nat := 0x55f055ff55005500
def w158 : Nat := 0xaaf0aaffaa00aa00
def w159 : Nat := 0xff33ff3300000000
def w160 : Nat := 0xffccff00cccc0000
def w161 : Nat := 0xff00ff00000000
def w162 : Nat := 0xffccff00ffccff00
def w163 : Nat := 0xfff0fff0f0f0f0f0
def w164 : Nat := 0xf000c0f0f0c0c
def w165 : Nat := 0xffffffffff00ff00
def w166 : Nat := 0xff00ffff00ff00
def w167 : Nat := 0xff00ff0000000000
def w168 : Nat := 0x3300ff00000000
def w169 : Nat := 0x2233aaff2222aaaa
def w170 : Nat := 0xfcfcf0f0fcfcf0f0
def w171 : Nat := 0x3333ffff00000000
def w172 : Nat := 0xcccccccc00000000
def w173 : Nat := 0xffff000000000000
def w174 : Nat := 0x5550555055005500
def w175 : Nat := 0x5500550055505550
def w176 : Nat := 0xff00ffff00000000
def w177 : Nat := 0xff00ff3300ff00cc
def w178 : Nat := 0xf000c0f0f0f0f0
def w179 : Nat := 0xff00ccff00ff00
def w180 : Nat := 0xff00cc00ff00cc
def w181 : Nat := 0xf0f0f0f0f000f030
def w182 : Nat := 0xcc00cccccccccc
def w183 : Nat := 0xff0000ffff0000
def w184 : Nat := 0x5550554055005500
def w185 : Nat := 0x5500551055505550
def w186 : Nat := 0xff33ccff00ff00
def w187 : Nat := 0xf0f3f0f3f0f0f0f0
def w188 : Nat := 0xf2f3f2f3f2f2f2f2
def w189 : Nat := 0xf3f3f3f3f0f0f0f0
def w190 : Nat := 0xf0f0f0fff0f0f0f0
def w191 : Nat := 0xf0f0fafff0f0fafa
def w192 : Nat := 0xf0f0f000f0f0f00
def w193 : Nat := 0xf0f0fffff0f0f0f0
def w194 : Nat := 0xc0f0c0c0f0f0c0c
def w195 : Nat := 0xccffcccc00000000
def w196 : Nat := 0xf0f000c0f0f0c0c
def w197 : Nat := 0xffff00cc00000000
def w198 : Nat := 0x88cc88cc88cc88cc
def w199 : Nat := 0xaaff0000aaff0000
def w200 : Nat := 0x7733773300000000
def w201 : Nat := 0xffff88cc88cc88cc
def w202 : Nat := 0xafff8cccafff8ccc
def w203 : Nat := 0x5000500050005000
def w204 : Nat := 0x5f0f4c0c5f0f4c0c
def w205 : Nat := 0xa0f0a0f0a0f0a0f0
def w206 : Nat := 0x5500ffff00000000
def w207 : Nat := 0xeeffccccaaff0000
def w208 : Nat := 0x5500550000000000
def w209 : Nat := 0xffffffff55005500
def w210 : Nat := 0x55005500
def w211 : Nat := 0xffffccccaaff88cc
def w212 : Nat := 0xaaffaaff00000000
def w213 : Nat := 0xaaff88cc00000000
def w214 : Nat := 0xfc00fc00000000
def w215 : Nat := 0xff03ff0300000000
def w216 : Nat := 0xfffcfffcff00ff00
def w217 : Nat := 0xfcfcfcfc00000000
def w218 : Nat := 0xff0cff0c00000000
def w219 : Nat := 0xf300f300000000
def w220 : Nat := 0xfff3fff3ff00ff00
def w221 : Nat := 0xf3f3f3f300000000
def w222 : Nat := 0xc000c0f0f0f0f0
def w223 : Nat := 0xffff00cc00cc00cc
def w224 : Nat := 0xff00ff00
def w225 : Nat := 0x5500773300000000
def w226 : Nat := 0xddccddcc55005500
def w227 : Nat := 0xfff0ccc0fff0ccc
def w228 : Nat := 0xff0fcc0cff0fcc0c
def w229 : Nat := 0xf0f0c0cffffcccc
def w230 : Nat := 0xf0f0f0f000000000
def w231 : Nat := 0xffffcccc0f0f0c0c
def w232 : Nat := 0xf0f0f0f0
def w233 : Nat := 0xff00ff3300000000
def w234 : Nat := 0xffffcccc00ff00cc
def w235 : Nat := 0xffff550055005500
def w236 : Nat := 0xffffddcc55005500
def w237 : Nat := 0xffffffccff00ff00
def w238 : Nat := 0x5500440000000000
def w239 : Nat := 0x110055005500
def w240 : Nat := 0xf0f0c0c000000000
def w241 : Nat := 0x3030f0f0f0f0
def w242 : Nat := 0xff00cc0000000000
def w243 : Nat := 0x3300ff00ff00
def w244 : Nat := 0x5500ddcc00000000
def w245 : Nat := 0xff00ffccff00ffcc
def w246 : Nat := 0xff00ffcc00000000
def w247 : Nat := 0xffff773355005500
def w248 : Nat := 0xffffff33ff00ff00
def w249 : Nat := 0x7733550000000000
def w250 : Nat := 0xff33ff00ff33ff00
def w251 : Nat := 0xff33ff0000000000
def w252 : Nat := 0xddccffff55005500
def w253 : Nat := 0xffccffffff00ff00
def w254 : Nat := 0xf0c0f0c0f000f000
def w255 : Nat := 0xccffcccc00ff0000
def w256 : Nat := 0xff00f000000000
def w257 : Nat := 0xff00ff0f00000000
def w258 : Nat := 0xfffff0f000000000
def w259 : Nat := 0xfffffff0ff00ff00
def w260 : Nat := 0xff0fff0000000000
def w261 : Nat := 0xf000ff00000000
def w262 : Nat := 0xfff0ffffff00ff00
def w263 : Nat := 0xf0f0ffff00000000
def w264 : Nat := 0xf00000f0f0f0f0
def w265 : Nat := 0xf0f0f000f000f000
def w266 : Nat := 0xff0cff0c0f0c0f0c
def w267 : Nat := 0xaa00aa00aaaaaaaa
def w268 : Nat := 0xf0f3f0f3f000f000
def w269 : Nat := 0x5555555555005500
def w270 : Nat := 0xaafaaafaaafaaafa
def w271 : Nat := 0xfff0fff0ff00ff00
def w272 : Nat := 0xf0ffc0cc00ff00cc
def w273 : Nat := 0xf000f00ff00ff00
def w274 : Nat := 0xff00cc000f000c
def w275 : Nat := 0xff00ff00fff0fff0
def w276 : Nat := 0xff00ff000f000f00
def w277 : Nat := 0xff00ccf0fff0fc
def w278 : Nat := 0xaaffaaeeaaffaaee
def w279 : Nat := 0xaafaaaeaaafaaaea
def w280 : Nat := 0xaaffaaeeaaaaaaaa
def w281 : Nat := 0xffffffff00ff00cc
def w282 : Nat := 0xaaaaaaaaaaffaaee
def w283 : Nat := 0xff00cc
def w284 : Nat := 0xfff0fff3f0f0f0f0
def w285 : Nat := 0xcc00cc00000000
def w286 : Nat := 0xff000000000000
def w287 : Nat := 0x88cc88cc88888888
def w288 : Nat := 0xaaff0000aaaa0000
def w289 : Nat := 0xaaff88ccaaaa8888
def w290 : Nat := 0xff00ff30fff0fff0
def w291 : Nat := 0xff00cf000f000f00
def w292 : Nat := 0xfff0fcf0f0f0f0f0
def w293 : Nat := 0x5555554455005500
def w294 : Nat := 0xf00030f0f0f0f0
def w295 : Nat := 0xffff333300000000
def w296 : Nat := 0xff003300000000
def w297 : Nat := 0x33003300000000
def w298 : Nat := 0xaaff2233aaaa2222
def w299 : Nat := 0x2233223322222222
def w300 : Nat := 0x3333333300000000
def w301 : Nat := 0xc000f0f0f0f0f0
def w302 : Nat := 0xccccffff00000000
def w303 : Nat := 0xcc00ff00000000
def w304 : Nat := 0xff00000000
def w305 : Nat := 0x88ccaaff8888aaaa
def w306 : Nat := 0xaaff0000aaaa
def w307 : Nat := 0xffffff00ffffff00
def w308 : Nat := 0xffff00000000
def w309 : Nat := 0xf300f3f0f0f0f0
def w310 : Nat := 0xff0fff000f0f0f00
def w311 : Nat := 0xf0f0f0fff000f000
def w312 : Nat := 0xccffccccffffcccc
def w313 : Nat := 0xffff00ccffffcccc
def w314 : Nat := 0xf000fff0f0f0f0
def w315 : Nat := 0xffff4400ffff4400
def w316 : Nat := 0xbbff0000bbff0000
def w317 : Nat := 0xd0c0d0c0d0c0d0c0
def w318 : Nat := 0xd0c0d0c0d0c0d0c
def w319 : Nat := 0xddccddcc00000000
def w320 : Nat := 0xcdcccdcccdcccdcc
def w321 : Nat := 0xc8ccc8ccc8ccc8cc
def w322 : Nat := 0xffff0500ffff0500
def w323 : Nat := 0xfaff0000faff0000
def w324 : Nat := 0xffffffff05000500
def w325 : Nat := 0xfafffaff00000000
def w326 : Nat := 0xddccccccddcccccc
def w327 : Nat := 0x88cccccc88cccccc
def w328 : Nat := 0xf0f05000f0f05000
def w329 : Nat := 0xf0f05000f0f0500
def w330 : Nat := 0xffff550000000000
def w331 : Nat := 0xddccddcccccccccc
def w332 : Nat := 0x88cc88cccccccccc
def w333 : Nat := 0xf5f0f5f0f0f0f0f0
def w334 : Nat := 0xffff5500ffff0000
def w335 : Nat := 0xaaff0000ffff0000
def w336 : Nat := 0xcccccccc44004400
def w337 : Nat := 0x3333333311001100
def w338 : Nat := 0xf0f0f0f05000500
def w339 : Nat := 0xffff000055000000
def w340 : Nat := 0xffff00005500
def w341 : Nat := 0xffffc0c0ffffc0c0
def w342 : Nat := 0x3f3f00003f3f0000
def w343 : Nat := 0xa8fca8fca8fca8fc
def w344 : Nat := 0xfc00fc00fc00fc
def w345 : Nat := 0x5d0c5d0c5d0c5d0c
def w346 : Nat := 0xff0cff0cff0cff0c
def w347 : Nat := 0xffffcc00ffffcc00
def w348 : Nat := 0x33ff000033ff0000
def w349 : Nat := 0xffccffcc00000000
def w350 : Nat := 0xaaff88ccaaff88cc
def w351 : Nat := 0xffffcccc
def w352 : Nat := 0x5500ddcc5500ddcc
def w353 : Nat := 0x7733550077335500
def w354 : Nat := 0xffff0000
def w355 : Nat := 0xffff0000ffffcccc
def w356 : Nat := 0xffff000033330000
def w357 : Nat := 0xcccccccc
def w358 : Nat := 0x7733773355005500
def w359 : Nat := 0xc0c0c0c0f0f0f0f0
def w360 : Nat := 0xff33ff33ff00ff00
def w361 : Nat := 0xcfcccfcccfcccfcc
def w362 : Nat := 0xc0ccc0ccc0ccc0cc
def w363 : Nat := 0xffff0f00ffff0f00
def w364 : Nat := 0xffffffff0f000f00
def w365 : Nat := 0xf0fff0ff00000000
def w366 : Nat := 0xaaffa0f0aaffa0f0
def w367 : Nat := 0xff00f000ff00f0
def w368 : Nat := 0x5f0f55005f0f5500
def w369 : Nat := 0xff0fff00ff0fff00
def w370 : Nat := 0xccccccccc0c0c0c0
def w371 : Nat := 0x3333333330303030
def w372 : Nat := 0xffff0000f0f00000
def w373 : Nat := 0xffff0000f0f0
def w374 : Nat := 0xffccccccffcccccc
def w375 : Nat := 0xcccccc00cccccc
def w376 : Nat := 0xf0f0f000f0f0f000
def w377 : Nat := 0xffffff0000000000
def w378 : Nat := 0xffccffcccccccccc
def w379 : Nat := 0xffffff00ffff0000
def w380 : Nat := 0xcccccccccc00cc00
def w381 : Nat := 0x3333333333003300
def w382 : Nat := 0xf0f0f0f0f000f00
def w383 : Nat := 0xffff0000ff000000
def w384 : Nat := 0xffff0000ff00
def w385 : Nat := 0xccccccccffffcccc
def w386 : Nat := 0xcccccccc0000cccc
def w387 : Nat := 0x5500ffff55005500
def w388 : Nat := 0xf0f00000f0f0f0f0
def w389 : Nat := 0xff00ffffff00ff00
def w390 : Nat := 0x5540554055405540
def w391 : Nat := 0xaafeaafeaafeaafe
def w392 : Nat := 0xfc00fcfcfcfcfc
def w393 : Nat := 0x5504550455045504
def w394 : Nat := 0xff0cff0c0c0c0c0c
def w395 : Nat := 0x33cc33cc33cc33cc
def w396 : Nat := 0xff33ff33cc00cc00
def w397 : Nat := 0xffffcc00cc00cc00
def w398 : Nat := 0xffccffcc33003300
def w399 : Nat := 0xf0c0f0cffccffcc
def w400 : Nat := 0xffccffcc0f0c0f0c
def w401 : Nat := 0xcc00ccffccffcc
def w402 : Nat := 0xffccffcc00cc00cc
def w403 : Nat := 0xaaeeaaeeaaeeaaee
def w404 : Nat := 0xff33000000000000
def w405 : Nat := 0xaaffaaaaaaffaaaa
def w406 : Nat := 0xcc00ccffff00cc
def w407 : Nat := 0xf000c000f000c0
def w408 : Nat := 0xf000f030f000f030
def w409 : Nat := 0x5500554455005544
def w410 : Nat := 0xff00ffcc0000cccc
def w411 : Nat := 0x5511550055115500
def w412 : Nat := 0xff33ff0033330000
def w413 : Nat := 0x5544554455005500
def w414 : Nat := 0xffccccccff000000
def w415 : Nat := 0xaaffaaffaaeeaaee
def w416 : Nat := 0x5500550055445544
def w417 : Nat := 0xff0000ccffcccc
def w418 : Nat := 0x5511551155005500
def w419 : Nat := 0xff00ff00ff00ff0
def w420 : Nat := 0xfff0fff00f000f00
def w421 : Nat := 0x5550550055505500
def w422 : Nat := 0xaaffaafaaaffaafa
def w423 : Nat := 0xff00f0fffff0f0
def w424 : Nat := 0x5505550055055500
def w425 : Nat := 0xff0fff000f0f0000
def w426 : Nat := 0xf0f0f00ffffff00
def w427 : Nat := 0xaaffaaffaafaaafa
def w428 : Nat := 0xffffff000f0f0f00
def w429 : Nat := 0xffff0000ffff00
def w430 : Nat := 0xff00ffffff000000
def w431 : Nat := 0xff0000ffffff00
def w432 : Nat := 0xffffff0000ff0000
def w433 : Nat := 0xffffff000000ff00
def w434 : Nat := 0xcc00cccc00000000
def w435 : Nat := 0xff33000033330000
def w436 : Nat := 0xcc00cccc0000cccc
def w437 : Nat := 0xf000f00000000
def w438 : Nat := 0x5555550055005500
def w439 : Nat := 0xaaffaaffaaffaaaa
def w440 : Nat := 0x5500550055555500
def w441 : Nat := 0x5500555555005500
def w442 : Nat := 0x4400440044004400
def w443 : Nat := 0xddccddccddccddcc
def w444 : Nat := 0x1100110011001100
def w445 : Nat := 0xf5f0f5f0f5f0f5f0
def w446 : Nat := 0x500050005000500
def w447 : Nat := 0x5500000055000000
def w448 : Nat := 0xffff5500ffff5500
def w449 : Nat := 0x550000005500
def w450 : Nat := 0xffffffffcccccccc
def w451 : Nat := 0xfffffffff0f0f0f0
def w452 : Nat := 0xf0f0f0f00000000
def w453 : Nat := 0xffffffffffff0000
def w454 : Nat := 0xffc0ffc0ffc0ffc0
def w455 : Nat := 0x3f003f003f003f00
def w456 : Nat := 0xfc00fc00fc00fc00
def w457 : Nat := 0xf300f300f300f300
def w458 : Nat := 0x33ff33ff00000000
def w459 : Nat := 0xccffccff00000000
def w460 : Nat := 0xff003300ff003300
def w461 : Nat := 0xcc00ff00cc00ff00
def w462 : Nat := 0x33003300ff00ff00
def w463 : Nat := 0xff00ff00cc00cc00
def w464 : Nat := 0xff00ff00cc00cc
def w465 : Nat := 0xff00ff00ffccffcc
def w466 : Nat := 0xff00ff0033003300
def w467 : Nat := 0xcc00cc00ff00ff00
def w468 : Nat := 0x5550555055505550
def w469 : Nat := 0xfff0fff000000000
def w470 : Nat := 0xfff0ff00fff0ff00
def w471 : Nat := 0xf000ff00f000ff00
def w472 : Nat := 0xff00ff00f000f000
def w473 : Nat := 0xff00ff00f000f0
def w474 : Nat := 0xffffff00000000
def w475 : Nat := 0x5555550055555500
def w476 : Nat := 0xffff00ff00000000
def w477 : Nat := 0xff00ff00ff00
def w478 : Nat := 0xff00ff00ff000000
def w479 : Nat := 0xff00ff00ff0000
def w480 : Nat := 0xff00ff00ffffff00
def w481 : Nat := 0xff00ff000000ff00
def w482 : Nat := 0xff000000ff00ff00

def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x20,0x80]
def s0_QM : List Nat := [0x1,0x2,0x10,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x5c5c5c5c5c5c5c5c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x4,0x8,0x10,0x40]
def s1_QM : List Nat := [0x1,0x2,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xdadadadadadadada
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x8,0x10,0x40,0x80]
def s2_QM : List Nat := [0x1,0x4,0x20]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w3,w0],[w4,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w7,w2],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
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
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x7474747474747474
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x4,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x2,0x8,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x1212121212121212
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x10]
def s5_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w9,w10],[w6,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w9,w2],[w6,w1,w2],[w0,w1,w10],[w8,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1010]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0xdededededededede
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,6,7],[0,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x80]
def s6_QM : List Nat := [0x1,0x20]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w8,w9],[w6,w10]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w9,w2],[w6,w1,w2],[w0,w1,w10],[w8,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [0x110]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0xbcbcbcbcbcbcbcbc
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x8,0x10,0x20,0x80]
def s7_QM : List Nat := [0x1,0x2,0x40]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w3,w1],[w11,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w5,w1,w2],[w12,w1,w2],[w13,w1,w2],[w14,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x2828282828282828
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x8,0x20]
def s8_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w5,w13],[w15,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w13,w0,w1],[w15,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x3838383838383838
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x8,0x10,0x20]
def s9_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w1,w16],[w17,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w5,w1,w2],[w12,w1,w2],[w1,w2,w18],[w15,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x6060606060606060
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x20,0x40]
def s10_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w13,w7],[w8,w14]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w13,w1,w2],[w14,w1,w2],[w0,w7,w2],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [0x1010]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x4848484848484848
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x8,0x40]
def s11_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w5,w7],[w19,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w5,w1,w2],[w12,w1,w2],[w0,w7,w1],[w19,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 4 [0x1010]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x550c550c550c550c
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,8,10,12,14],[0,1,4,5,6,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x8,0x100,0x400,0x1000,0x4000]
def s12_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xa3aca3aca3aca3ac
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xcccccccccccccccc,3,[0,2,3],true),(0xff00ff00ff00ff,3,[0,1,2],false),(0xff00ff00ff00ff00,3,[0,1,2],true)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,8,9,13,15],[0,1,4,6,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x4,0x8,0x20,0x80,0x100,0x200,0x2000,0x8000]
def s13_QM : List Nat := [0x1,0x2,0x10,0x40,0x400,0x800,0x1000,0x4000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 14 14 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,4,14,15,16,17,5,6,7,8,9,10,11,12],[13,1]]
def s13_d_1 : List (List Nat) := [[w21,w22],[w23,w10],[w24,w25],[w19,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 4 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w13,w10,w22],[w24,w14,w10],[w19,w14,w22],[w19,w24,w13]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 4) (nx := s13_x_1) (decHints s13_P 8 [0x76746554]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w2,w10,w22],[w24,w0,w2,w10],[w19,w0,w2,w22],[w19,w24,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [0x7654]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w10,w20],[w19,w0,w2,w20],[w0,w1,w2,w22],[w24,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 28 [0x1b0b20e1541122a9,0x4b82e364883b2b76,0x755b]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 21 [0x212514211e06b6e0,0x73868321]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0xafacafacafacafac
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7,8,9,10,11,13,15],[0,1,4,6,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def s14_QM : List Nat := [0x1,0x2,0x10,0x40,0x1000,0x4000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x5350535053505350
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,6,8,9,12,14],[0,1,2,3,5,7,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x10,0x40,0x100,0x200,0x1000,0x4000]
def s15_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x80,0x400,0x800,0x2000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0x0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0xd0a0d0a0d0a0d0a
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,8,10,11],[0,2,4,5,6,7,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x8,0x100,0x400,0x800]
def s16_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x200,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x7e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0xfdfafdfafdfafdfa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,10,11,12,13,14,15],[0,2,9])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x4,0x200]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 7 13 3 8 78536544841 549755813887 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x7e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0xaca0aca0aca0aca0
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[5,7,10,11,13,15],[0,1,2,3,4,6,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x1000,0x4000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0xace0ace0ace0ace0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x200,0x1000,0x4000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s19_d_3 : List (List Nat) := [[w27,w0,w2,w20],[w28,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w14,w1,w2,w20],[w0,w1,w29,w2,w20],[w24,w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 8 [0x14302211]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 13 [0x5547e01e132e11e0,0x6]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 0xafe0afe0afe0afe0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,7,8,9,10,11,13,15],[0,1,2,3,4,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x1000,0x4000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0xa800a800a800a80
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[7,9,11],[0,1,2,3,4,5,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x80,0x200,0x800]
def s21_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0xa3a0a3a0a3a0a3a0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,7,8,9,13,15],[0,1,2,3,4,6,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x20,0x80,0x100,0x200,0x2000,0x8000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x400,0x800,0x1000,0x4000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0x0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0xdc00dc00dc00dc0
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,8,10,11],[0,1,2,3,4,5,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x40,0x80,0x100,0x400,0x800]
def s23_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x200,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,10,11,18,12,13,14,15,16,17,2,3,4,5,6],[7,8,9,19,20,21]]
def s23_d_2 : List (List Nat) := [[w6,w2,w30],[w6,w31,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w30],[w0,w1,w32,w2],[w0,w1,w31,w20],[w33,w0,w1,w20],[w0,w2,w34,w20],[w27,w0,w2,w20],[w0,w35,w2,w20],[w36,w0,w2,w20],[w37,w24,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 2 [0x32]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 9 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w0,w7,w1,w2,w20],[w0,w1,w2,w10,w20],[w19,w0,w1,w2,w20],[w8,w0,w1,w2,w20],[w0,w38,w1,w2,w20],[w0,w1,w2,w20,w39],[w40,w0,w1,w2,w20],[w41,w0,w1,w2,w20],[w0,w1,w29,w2,w20],[w0,w1,w2,w20,w22],[w37,w0,w1,w2,w20],[w24,w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 9) (nx := s23_x_3) (decHints s23_P 42 [0x32012b01011b0b01,0x6b0165105b4b013b,0x401a9108701107b,0x41]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 12 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 12) (nx := s23_x_4) (decHints s23_P 21 [0x7653215e012e0100,0xab9b8b4a98]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 0xda00da00da00da00
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[9,11,12,14,15],[0,1,2,3,4,5,6,7,8,10,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x200,0x800,0x1000,0x4000,0x8000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x2000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xb888b888b888b888
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,11,12,13,15],[0,1,2,4,5,6,8,9,10,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x8,0x80,0x800,0x1000,0x2000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x4000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x8b888b888b888b88
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,8,9,11,15],[0,1,2,4,5,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x8,0x80,0x100,0x200,0x800,0x8000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0x1200120012001200
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[9,12],[0,1,2,3,4,5,6,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x200,0x1000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16383 2 14 16384 16385 268435455 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xae0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0xdeccdeccdeccdecc
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,7,9,10,11,12,14,15],[0,1,4,5,8,13])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def s28_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x2000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x7e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0xb8c8b8c8b8c8b8c8
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,11,12,13,15],[0,1,2,4,5,8,9,10,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x8,0x40,0x80,0x800,0x1000,0x2000,0x8000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x200,0x400,0x4000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s29_d_3 : List (List Nat) := [[w42,w0,w1,w20],[w43,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w12,w1,w2,w20],[w0,w38,w1,w2,w20],[w41,w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 8 [0x14302211]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 15 [0x5541e01e11e032e1,0x3e06]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 0x32c832c832c832c8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,6,7,9,12,13],[0,1,2,4,5,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x8,0x40,0x80,0x200,0x1000,0x2000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x400,0x800,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x2e0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 0x3080308030803080
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s31_B s9_B s9_L (by decide +kernel)
def s31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[7,12,13],[0,1,2,3,4,5,6,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x80,0x1000,0x2000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8191 3 13 8192 67117057 549755813887 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x7e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0x2388238823882388
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,7,8,9,13],[0,1,2,4,5,6,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x8,0x80,0x100,0x200,0x2000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x400,0x800,0x1000,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,10,11,18,12,13,14,15,16,17,2,3,4,5,6],[7,8,9,19,20,21]]
def s32_d_2 : List (List Nat) := [[w14,w1,w44],[w14,w45,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 2 = s32_d_2.length := rfl
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w44],[w0,w46,w1,w2],[w0,w45,w2,w20],[w47,w0,w2,w20],[w1,w48,w2,w20],[w49,w1,w2,w20],[w50,w1,w2,w20],[w51,w1,w2,w20],[w40,w41,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 2) (nx := s32_x_2) (decHints s32_P 2 [0x32]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 9 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w5,w0,w1,w2,w20],[w0,w1,w9,w2,w20],[w6,w0,w1,w2,w20],[w12,w0,w1,w2,w20],[w52,w0,w1,w2,w20],[w0,w1,w2,w20,w53],[w54,w0,w1,w2,w20],[w55,w0,w1,w2,w20],[w0,w38,w1,w2,w20],[w0,w1,w2,w20,w39],[w40,w0,w1,w2,w20],[w41,w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 9) (nx := s32_x_3) (decHints s32_P 42 [0x32012b01011b0b01,0x6b0110655b4b013b,0x40110a90187107b,0x41]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 12 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 12) (nx := s32_x_4) (decHints s32_P 25 [0xa9870e01006532,0x12e0ab9b8b40e01]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0xaaf3aaccaaf3aacc
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,18,22),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,9,11,13,15,16,17,20,21,22,23,25,27,29,31],[0,1,4,5,8,10,12,14,18,19,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s33_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x40000,0x80000,0x1000000,0x4000000,0x10000000,0x40000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x22fe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 0xaaccea00aaccea00
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s34_B s19_B s19_L (by decide +kernel)
def s34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[9,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,6,7,8,10,12,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x200,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x22fe0]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 0xaaf3fa00aaf3fa00
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s35_B s19_B s19_L (by decide +kernel)
def s35_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[9,11,12,13,14,15,16,17,20,21,22,23,25,27,29,31],[0,1,2,3,4,5,6,7,8,10,18,19,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x40000,0x80000,0x1000000,0x4000000,0x10000000,0x40000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1efe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 0xa3aca0a0a3aca0a0
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s13_B s13_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,7,13,15,18,19,21,23,24,25,29,31],[0,1,2,3,4,6,8,9,10,11,12,14,16,17,20,22,26,27,28,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x20000000,0x80000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x40000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x22fe0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T : Nat := 0xafacf0e0afacf0e0
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s37_B s19_B s19_L (by decide +kernel)
def s37_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[5,6,7,12,13,14,15,18,19,21,23,24,25,26,27,29,31],[0,1,2,3,4,8,9,10,11,16,17,20,22,28,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s37_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x400000,0x10000000,0x40000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1dfe0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 0xafa0e0a0afa0e0a0
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s38_B s29_B s29_L (by decide +kernel)
def s38_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[5,7,13,14,15,21,23,24,25,26,27,29,31],[0,1,2,3,4,6,8,9,10,11,12,16,17,18,19,20,22,28,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x20,0x80,0x2000,0x4000,0x8000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x10000000,0x40000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x22fe0]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T : Nat := 0xacafe0e0acafe0e0
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s39_B s19_B s19_L (by decide +kernel)
def s39_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[5,6,7,13,14,15,16,17,18,19,21,23,26,27,29,31],[0,1,2,3,4,8,9,10,11,12,20,22,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x20,0x40,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x200,0x400,0x800,0x1000,0x100000,0x400000,0x1000000,0x2000000,0x10000000,0x40000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x1efe0]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 0xd0ac0800d0ac080
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s40_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s40_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s40_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s40_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s40_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s40_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s40_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s40_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s40_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s40_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s40_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_11 : SliceProp true s40_R s40_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s40_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_12 : SliceProp true s40_R s40_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s40_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_13 : SliceProp true s40_R s40_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s40_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_14 : SliceProp true s40_R s40_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s40_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_15 : SliceProp true s40_R s40_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s40_B s8_B s8_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x303030303030303,4,[0,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0x4444444444444444,4,[2,3,4],false),(0x3333000033330000,4,[0,2,3],false),(0x5500550055005500,4,[1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_15
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,2,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(2,1,3),(3,1,3)]),(1,[(3,1,3)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[7,14,15,17,19,24,26,27],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,18,20,21,22,23,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x80,0x4000,0x8000,0x20000,0x80000,0x1000000,0x4000000,0x8000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 30 30 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[2,3,4,5,8,0,1,6,7,9,10,11,12,13,30,32],[34,14,15,38,31,33,35,36,37,40,42,44,20,39,41,52],[19,16,17,18,43,45,46,47,48,49,50,51,53,54,68,29],[28,21,22,23,55,56,57,24,58,59,60,25,61,62,63,26],[64,65,66,67,27,69,70]]
def s40_d_4 : List (List Nat) := [[w57,w52,w2,w53,w56],[w52,w58,w2,w53,w56],[w0,w2,w59,w20,w56],[w57,w60,w0,w20,w56],[w57,w0,w2,w20,w61],[w62,w0,w2,w20,w56],[w60,w0,w58,w20,w56],[w0,w58,w2,w20,w61]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 8 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w63,w0,w1,w64,w20,w56],[w0,w1,w2,w65,w20,w56],[w66,w0,w1,w2,w20,w56],[w0,w1,w2,w67,w20,w56],[w63,w0,w1,w68,w2,w20],[w69,w0,w2,w70,w20,w56],[w57,w52,w0,w2,w20,w56],[w52,w0,w58,w2,w20,w56],[w71,w63,w52,w0,w1,w20],[w0,w72,w2,w73,w20,w56],[w63,w0,w1,w74,w20,w56],[w0,w1,w2,w75,w20,w56],[w76,w0,w1,w2,w20,w56],[w0,w1,w2,w77,w20,w56],[w63,w0,w1,w78,w2,w20],[w79,w0,w2,w80,w20,w56],[w57,w0,w2,w20,w53,w56],[w54,w57,w0,w2,w20,w56],[w57,w55,w0,w2,w20,w56],[w0,w58,w2,w20,w53,w56],[w54,w0,w58,w2,w20,w56],[w55,w0,w58,w2,w20,w56],[w0,w81,w2,w20,w82,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 8) (nx := s40_x_4) (decHints s40_P 47 [0x3b9312b106616090,0x15055109031b5c9b,0x45bab13b4b29312b,0xa30dbcb4bb29b]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 23 = s40_d_5.length := rfl
def s40_d_6 : List (List Nat) := [[w83,w0,w1,w2,w56],[w0,w1,w2,w64,w20,w56],[w0,w1,w68,w2,w20,w56],[w6,w0,w7,w2,w20,w56],[w84,w6,w0,w2,w20,w56],[w63,w6,w0,w1,w2,w20,w56],[w85,w0,w1,w2,w56],[w0,w1,w2,w70,w20,w56],[w52,w0,w1,w86,w2,w20,w56],[w52,w0,w1,w2,w20,w56,w87],[w71,w52,w0,w1,w2,w20,w56],[w63,w52,w0,w1,w2,w20,w56],[w0,w1,w2,w73,w20,w56],[w0,w1,w2,w88,w56],[w41,w0,w7,w2,w20,w56],[w89,w1,w2,w20,w56],[w0,w1,w32,w2,w56],[w0,w1,w2,w20,w90],[w0,w1,w91,w2,w20],[w49,w1,w2,w20,w56],[w0,w1,w2,w74,w20,w56],[w0,w1,w78,w2,w20,w56],[w84,w41,w0,w2,w20,w56],[w63,w41,w0,w1,w2,w20,w56],[w92,w1,w2,w20,w56],[w0,w1,w93,w20,w56],[w94,w0,w1,w20,w56],[w0,w1,w2,w95,w56],[w96,w1,w2,w20,w56],[w0,w1,w2,w80,w20,w56],[w97,w1,w2,w20,w56],[w0,w2,w98,w20,w56],[w57,w0,w2,w20,w56],[w99,w0,w1,w2,w56],[w100,w1,w2,w20,w56],[w0,w58,w2,w20,w56],[w101,w0,w2,w20,w56],[w0,w1,w2,w102,w56],[w71,w63,w0,w1,w20],[w0,w1,w2,w20,w82,w56],[w103,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 23) (nx := s40_x_5) (decHints s40_P 843 [0x25e71e25e81e21e7,0x77331e90e2a2292e,0x3616910e397a6262,0x9b85583b99a33936,0x600e7a6262334b00,0xb132b0e32b62b063,0xaa5b2b33855814ba,0x2aa662b3a3392322,0x29266322b922ba23,0x99aa2b3a3392232a,0x92b5b013b2334b43,0x1e71e81e11e81e79,0x71e11e41e11e71e1,0x4776b6171461471b,0x606032bb231b3277,0xc76177b177855844,0xb677c7b00785cba6,0xb478b8c707b058ad,0x7040e71b78b1c77,0x32322c27476b4606,0x760068558447731b,0xe81e01e81e41e09e,0x2b32239231b35e01,0x2b922b5532a1b1b2,0xe3931e15e71e11e3,0x11e81e3931e45e15,0xe11e31e11e31e41e,0xa1e11e3931e11e81,0x3e01e3933e11e01e,0xa1e11e41e35e01e1,0x1e11e3131e11e31e,0x92e29e71e21e11e4,0x1e81e91e80e2a3e2,0x910e3980b676790b,0xeb9883390e353515,0xb6767fb003c2552,0x32b52b053500b0b8,0x325521fb9c132b2e,0x55921b232880c2b3,0x9a1b2b322391b332,0x2b0c01eb233fb439,0x3a2e31e05e71e399,0x1e3935e01e41e01e,0xe3933e11e01ea1e1,0x1e31e45e01e13e01,0x31e01ea1e31e01e4,0x1e41e30b35e0301e,0x1e81e05e31e01e8,0xe81e15e71e11e75e,0xb67671e85e11e41,0x5050a832ac23a328,0x840e811855410e48,0x1e91e15e71e11e78,0xa1e31e11e45e11e4,0x45e35e132e11e41e,0xcb1e15e21e11e21e,0x81e47e11e4dcccbc,0xe41e11e91e81e15e,0x1e09e71e11e41e11,0x5e01e41e01e1b1e4,0xe00dfcecdb1e41e2,0x9e37e01e41e05e21,0x1e41e01ea1e432e0,0x41e01e81e41ea5e0,0x47e01e81e01e81e,0x5c8b1e99e41e096e,0xa8676780b1e95d5c,0x40e84883a32324c2,0xe750058445050804,0x1e81e01e81e41e09,0x5e0]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_x_6 := toC16 s40_d_6
theorem s40_n_6 : 41 = s40_d_6.length := by decide +kernel
def s40_d_7 : List (List Nat) := [[w5,w0,w1,w2,w20,w56],[w6,w0,w1,w2,w20,w56],[w13,w0,w1,w2,w20,w56],[w15,w0,w1,w2,w20,w56],[w52,w0,w1,w2,w20,w56],[w104,w0,w1,w2,w20,w56],[w105,w0,w1,w2,w20,w56],[w0,w7,w1,w2,w20,w56],[w0,w1,w2,w10,w20,w56],[w19,w0,w1,w2,w20,w56],[w8,w0,w1,w2,w20,w56],[w0,w38,w1,w2,w20,w56],[w41,w0,w1,w2,w20,w56],[w0,w106,w1,w2,w20,w56],[w0,w1,w2,w20,w56,w107],[w84,w0,w1,w2,w20,w56],[w108,w0,w1,w2,w20,w56],[w0,w1,w29,w2,w20,w56],[w24,w0,w1,w2,w20,w56],[w0,w1,w86,w2,w20,w56],[w0,w1,w2,w20,w56,w87],[w71,w0,w1,w2,w20,w56],[w63,w0,w1,w2,w20,w56],[w0,w1,w2,w109,w20,w56],[w110,w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := levelStep_fast (nl := 41) (nx := s40_x_6) (decHints s40_P 1500 [0x1e210e292121e626,0x20200e23b8225255,0xe673e673e621e62b,0xe21b220b2e292e21,0x31e6262ba2ba5e90,0x835350e310e39b31,0x67ae6264b30300e3,0x23323a23323ab22e,0xbb92b9a9a935b233,0xe620e130e16161ea,0xe1cb81151551e10,0x1e674e615e641010,0xe10b2e11e41e91e1,0x6273737276161e41,0x700e7875750e70e,0x2e676e612e676db7,0xb4490b91b9199167,0xb41410b0b16b0b11,0x273737270e56b440,0xe756510e77b717,0xea2e64e55e67b707,0xeb2c8b1e51ea1e51,0x273737276061e53c,0x75750e710e7fb717,0x2e675e672e671e68,0xb1b1b0b41b1b4660,0x40b46b41b001b0,0xe06066b0b000b0b4,0xe010e040e020e030,0xe678e69c80050551,0xb1b1b0b1e42e603,0xe11e00b2e01e41e0,0xa1e12ab1e2617160,0x153e12111e4a1b6d,0x2e121410100e1815,0x22e46e142e20c2e2,0xa60e363731991233,0x2e1221211b441b1e,0x1910e23423323232,0x390e353538341419,0x26260e2a44a33030,0x2825250e23220e17,0xa19911e22b20200e,0x122112b441ba1b7d,0x49191910e243e212,0x61661e12b44a2b41,0x151554e1311ac711,0xc41101cc01e1bc81,0x1e41ea1e120e392d,0x32342332392122e1,0x2726260e21e45e13,0xb1e51e92a1e262ec,0x2510e292120e51e0,0xe592e22b20200e25,0x51e982e50e2a0e23,0x30e5736360e31e58,0x300e352510e3fc31,0xb0b920e30b20d30,0x33230c21e0b82e59,0x91e534c23322e525,0x627260e21e51d92b,0x1ba1b8da49941e2,0xe210e292120e02b0,0x1e242e2322825250,0x409049494220e020,0x1e420e31b22b00a9,0x60e0602d072e01ea,0x203323a234233260,0x9d012e01e4033e0,0x50bd082e0ad042e,0x200706063e05050e,0x805050e010e040e0,0xbcda1e425b1e20e0,0x2e04c5e24221e0a1,0x60e31e042e01e402,0x10e32b3130e07363,0xb42331e2835350e3,0x3421b001b1ea41b1,0xa4020e0223232332,0xe11e9a00a4004a4,0x10b1e161dd171616,0x53e12130e11e41e5,0x100e1511e51e41e,0x8781e5852e13e541,0x1e52838382878686,0x19aa9ed80800e851,0x10b440b82e511e0b,0xe515a4491e585199,0xe11e9581e541412,0xc8b1e161fd171616,0xf130e1400400f6c6,0x1e9193e120f12110,0x1151551e10e04004,0x10e0101e141130f8,0xc144192b2b940041,0x50f072e040f7c7c2,0x92b914416060e060,0x32e060f022e0902b,0xe043e010414170f0,0xe05050e05080f083,0x20e030e0706063,0x11e90e0805050e01,0xe11e090f8c8ceb1e,0xd012e01e11e01e91,0x3424746464741e03,0x1845454840e02434,0x1c3c14419bb4d90e,0x912b0e4140044d1c,0x141414400941d91c,0x41ea40043d010e01,0x2e56878687840b0b,0x84aa40b0b000b0b8,0xa00a1e5853828382,0x41e5858818a0f818,0x661e05505e505400,0x20e030e0b0f70060,0x1ea1e50510e040e0,0x51e41e00b01e51e4,0xe5051e082e51e01e,0x2]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_x_7 := toC16 s40_d_7
theorem s40_n_7 : 25 = s40_d_7.length := rfl
def s40_d_8 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_8 : LevelN true s40_T 8 s40_d_8 := levelStep_fast (nl := 25) (nx := s40_x_7) (decHints s40_P 40 [0x555b6ab64b69b63b,0xceb2c8bdb6cb6bb6,0x5ccbcac0c9cfb553,0x2d51d4c0dfcecdc5,0x5]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 9 := lowSearch s40_B s40_l_8 (by decide +kernel)

def s41_T : Nat := 0xfdfaf0f0fdfaf0f0
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,16,17),(1,25,27),(2,0,4),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s41_B s17_B s17_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[4,5,6,7,12,13,14,15,17,19,20,21,22,23,24,26,27,28,29,30,31],[0,1,2,3,8,9,10,11,16,18,25])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x10000,0x40000,0x2000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := [[w0,w1,w2,w20,w56]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0xfe0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def stop_T : Nat := 0xaaf3aaccfa00ea00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,12,28),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x3333333333333333,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[0,2,3,5],false) := mkSlice (w := 18) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x5555000055550000,6,[1,2,3,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[0,1,3,5],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,6,[0,1,3,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x3030303030303030,6,[0,3,4,5],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0x5050505050505050,5,[1,3,4,5],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xcccc0000cccc,5,[0,2,3,5],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x555500005555,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x55005500550055,5,[1,2,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[1,2,4,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0x505050505050505,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x303030303030303,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[0,1,3,4],false) := mkSlice (w := 36) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xf0f00000f0f,4,[0,1,3,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x3030000030300000,4,[0,3,5],false) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xc0c00000c0c00000,4,[0,3,5],false) := mkSlice (w := 22) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x1111000011110000,4,[2,3,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x505000005050,4,[1,3,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x1010101010101010,4,[3,4,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x4444000044440000,4,[2,3,5],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x444400004444,4,[2,3,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x55005500000000,4,[1,2,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x5000500050005,4,[1,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xa000a000a000a,4,[1,4,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xaa00aa00000000,4,[1,2,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x505050500000000,4,[1,3,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xc0c00000c0c0,4,[0,3,5],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x3030303000000000,3,[0,3,4],false) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xf0f000000000000,3,[0,1,3],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x303030300000000,3,[0,3,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,3,[0,3,4],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xcccc000000000000,3,[0,2,3],false) := mkSlice (w := 50) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xf0f00000000,3,[0,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0xc0c00000c0c,3,[0,3,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (0x303000003030000,3,[0,3,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (0xf0f000000000,3,[0,1,3],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(0x5555555555555555,9,[1,2,3,4,5],false),(0xffff0000ffff,7,[0,1,2,3,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xffffffff00000000,7,[0,1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0xcccc0000cccc0000,6,[0,2,3,5],false),(0x5555000055550000,6,[1,2,3,5],false),(0x4444444444444444,6,[2,3,4,5],false),(0xf0f00000f0f0,6,[0,1,3,5],false),(0xf0f0f0f00000000,6,[0,1,3,4],false),(0x3030303030303030,6,[0,3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0x5555555500000000,5,[1,2,3,4],false),(0x3333000033330000,5,[0,2,3,5],false),(0x5050505050505050,5,[1,3,4,5],false),(0xaaaaaaaa00000000,5,[1,2,3,4],false),(0x1111111111111111,5,[2,3,4,5],false),(0xcccc0000cccc,5,[0,2,3,5],false),(0x555500005555,5,[1,2,3,5],false),(0x55005500550055,5,[1,2,4,5],false),(0xaa00aa00aa00aa,5,[1,2,4,5],false),(0x505050505050505,5,[1,3,4,5],false),(0x303030303030303,4,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false),(0xf0f0f0f000000000,4,[0,1,3,4],false),(0xcccccccc00000000,4,[0,2,3,4],true),(0xf0f00000f0f,4,[0,1,3,5],false),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0xffff000000000000,4,[0,1,2,3],true),(0x3030000030300000,4,[0,3,5],false),(0xc0c00000c0c00000,4,[0,3,5],false),(0x1111000011110000,4,[2,3,5],false),(0x505000005050,4,[1,3,5],false),(0x1010101010101010,4,[3,4,5],false),(0x4444000044440000,4,[2,3,5],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0x444400004444,4,[2,3,5],false),(0x55005500000000,4,[1,2,4],false),(0x5000500050005,4,[1,4,5],false),(0xa000a000a000a,4,[1,4,5],false),(0xaa00aa00000000,4,[1,2,4],false),(0x505050500000000,4,[1,3,4],false),(0xc0c00000c0c0,4,[0,3,5],false),(0x3030303000000000,3,[0,3,4],false),(0xf0f000000000000,3,[0,1,3],true),(0x303030300000000,3,[0,3,4],false),(0xc0c0c0c00000000,3,[0,3,4],true),(0xcccc000000000000,3,[0,2,3],false),(0xf0f00000000,3,[0,1,3],false),(0xc0c00000c0c,3,[0,3,5],false),(0x303000003030000,3,[0,3,5],false),(0xf0f000000000,3,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(0,[(2,0,2)]),(1,[(3,0,3)]),(9,[(3,0,2)]),(4,[(3,0,2)]),(41,[(2,0,1)]),(0,[(0,0,2)]),(5,[(3,0,2)]),(14,[(3,0,1)]),(0,[(3,1,2)]),(12,[(3,0,2)]),(10,[(3,1,2)]),(0,[(0,1,2)]),(41,[(3,1,2)]),(0,[(0,2,3)]),(0,[(2,2,4)]),(0,[(0,0,3),(2,2,4)]),(0,[(0,0,3),(1,0,3),(2,2,4)]),(0,[(1,0,3),(2,2,4)]),(10,[(2,2,3)]),(12,[(3,0,2),(0,1,3)]),(0,[(3,0,3),(2,2,4)]),(0,[(0,2,4)]),(0,[(0,0,3),(0,2,4)]),(0,[(0,0,3),(1,0,3),(0,2,4)]),(0,[(1,0,3),(0,2,4)]),(10,[(0,2,3)]),(0,[(3,0,3),(0,2,4)]),(11,[(1,1,3)]),(11,[(3,1,3)]),(13,[(3,0,2),(1,1,2)]),(13,[(3,0,2),(2,1,2)]),(13,[(2,1,2),(3,0,2),(1,2,3)]),(0,[(0,0,3),(3,2,4)]),(0,[(0,0,3),(1,2,4)]),(13,[(3,2,3),(3,0,2),(1,1,2)]),(13,[(3,2,3),(3,0,2)]),(10,[(1,1,2)]),(13,[(3,0,2),(1,2,3)]),(0,[(2,0,3),(3,2,4)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(10,[(1,2,3)]),(10,[(3,2,3)]),(0,[(3,2,3)]),(0,[(3,2,4)]),(0,[(1,2,4)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,5,3)]),(13,[(1,1,2)]),(11,[(0,1,3)]),(9,[(3,2,3)]),(9,[(0,2,3)]),(1,[(3,3,4),(1,5,0)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,5,2)]),(0,[(2,0,1),(1,5,2),(3,2,4)]),(4,[(0,2,4)]),(5,[(0,2,4)]),(4,[(3,2,4)]),(0,[(2,0,1),(3,5,4)]),(0,[(2,0,1),(3,5,4),(3,2,4)]),(12,[(3,2,3)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(2,1,4)]),(1,[(2,2,4),(3,5,3)]),(12,[(0,2,3)]),(4,[(3,2,4),(1,5,0)]),(5,[(3,2,4),(1,5,0)]),(0,[(2,0,1),(3,2,4)]),(0,[(0,0,2),(3,5,3)]),(0,[(2,0,2),(3,5,4)]),(13,[(2,1,2)]),(13,[(3,2,3),(2,1,2)]),(39,[(2,0,1)]),(41,[(0,0,1)]),(5,[(3,2,4)]),(14,[(3,1,3)]),(1,[(0,3,4),(3,5,1)]),(13,[(2,1,2),(1,2,3)]),(0,[(0,0,3)]),(10,[(2,2,3),(3,2,3)]),(0,[(1,2,4),(0,5,1),(0,0,3)]),(0,[(2,2,4),(3,2,4),(0,0,3)]),(13,[(3,2,3),(1,1,2)]),(13,[(3,2,3)]),(0,[(1,0,3),(0,1,2)]),(10,[(0,1,2)]),(0,[(1,0,3),(2,1,2)]),(10,[(2,1,2)]),(14,[(0,1,3)]),(0,[(1,0,3),(0,1,4)]),(10,[(0,1,3)]),(0,[(1,0,3),(2,1,4)]),(10,[(2,1,3)]),(33,[(3,0,1)]),(13,[(1,2,3)]),(0,[(0,2,4),(3,5,1),(2,0,3)]),(5,[(0,2,4),(3,5,3)]),(0,[(1,2,4),(0,5,1),(2,0,3)]),(0,[(1,2,4),(0,5,1),(3,0,3)]),(0,[(2,2,4),(3,2,4),(3,0,3)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,5,2)]),(0,[(2,0,4)]),(0,[(2,0,4),(3,5,3)]),(0,[(3,1,3),(0,1,2)]),(0,[(3,1,2),(3,5,0)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,5,4)]),(0,[(3,1,2),(3,5,4)]),(0,[(0,1,3)]),(0,[(0,1,3),(3,5,0)]),(0,[(3,1,3)]),(0,[(3,1,3),(1,5,2)]),(0,[(3,1,3),(1,5,2),(3,2,4)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,1,3),(3,5,4),(3,2,4)]),(0,[(3,1,3),(2,1,4)]),(0,[(3,1,3),(3,2,4)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,5,0)]),(0,[(1,1,4),(0,5,2)]),(0,[(1,1,4),(2,5,2)]),(0,[(1,1,4),(0,5,3)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3),(3,5,0)]),(0,[(3,2,3),(3,5,4)]),(39,[(3,1,2)]),(41,[(0,1,2)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4),(1,5,1)]),(0,[(0,2,4),(3,5,1)]),(0,[(0,2,4),(3,5,3)]),(0,[(1,2,4),(0,5,0)]),(0,[(1,2,4),(0,5,1)]),(0,[(1,2,4),(2,5,1)]),(0,[(1,2,4),(0,5,3)]),(0,[(2,2,4),(3,2,4)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(2,3,4)]),(0,[(2,3,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,14,15,25,27,28,29,30,31,34,35,38,39,41,43,45,47,48,49,52,53,54,55,57,59,61,63],[0,1,2,3,4,5,6,7,8,10,12,16,17,18,19,20,21,22,23,24,26,32,33,36,37,40,42,44,46,50,51,56,58,60,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x200,0x800,0x2000,0x4000,0x8000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 201 201 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,10,15,11,1,2,41,19,9,5,8,4,13,3,6,7],[12,14,16,42,29,27,17,18,39,21,20,0,22,35,24,32],[84,28,31,26,36,38,33,40,47,81,99,37,30,59,57,63],[48,106,34,52,118,60,68,44,43,109,115,108,58,62,53,54],[51,25,107,50,65,114,122,83,134,49,124,123,113,75,74,132],[56,238,277,133,203,270,88,94,46,201,218,128,255,256,283,146],[428,457,202,204,206,222,237,239,241,242,243,248,253,254,261,263],[269,271,278,279,282,208,211,212,213,214,216,217,220,224,228,229],[230,234,235,236,240,246,247,249,251,252,257,262,267,268,280,281],[287,288,296,297,298,321,366,429,100,101,207,210,45,215,221,223],[227,232,233,245,137,250,259,265,273,275,276,285,286,289,290,291],[292,300,303,304,78,80,82,308,312,319,326,335,352,367,371,386],[393,405,416,438,445,451,456,458,521,205,209,219,225,226,231,244],[266,141,272,274,284,294,295,299,301,305,311,313,315,320,324,328],[336,350,351,353,361,362,368,375,415,420,426,437,466,468,498,564],[79,86,91,260,293,302,306,307,309,314,316,317,318,323,327,329],[331,340,344,345,346,348,105,349,356,358,360]]
def stop_d_3 : List (List Nat) := [[w111,w112,w20,w113],[w111,w114,w20,w113],[w111,w115,w20,w113],[w111,w116,w20,w113],[w117,w0,w20,w113],[w118,w0,w119,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 6 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w120,w121,w0,w20,w113],[w121,w122,w0,w106,w20],[w123,w0,w106,w2,w20],[w111,w124,w20,w107,w113],[w111,w125,w20,w107,w113],[w126,w111,w20,w107,w113],[w111,w127,w20,w107,w113],[w118,w128,w0,w20,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 6 [0xfe8f82f91f72fe1f,0x92]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w55,w129,w106,w20,w107,w113],[w55,w130,w1,w20,w56,w113],[w55,w129,w1,w20,w56,w131],[w55,w132,w106,w2,w20,w113],[w55,w133,w1,w20,w56,w113],[w55,w106,w134,w20,w107,w113],[w55,w106,w2,w20,w135,w113],[w55,w1,w136,w20,w56,w113],[w137,w55,w1,w20,w56,w113],[w55,w1,w134,w20,w56,w131],[w138,w1,w2,w20,w56,w113],[w139,w1,w2,w20,w56,w113],[w40,w55,w2,w107,w140,w113],[w141,w55,w106,w20,w107,w113],[w142,w55,w106,w2,w20,w113],[w55,w106,w143,w20,w107,w113],[w55,w106,w2,w20,w144,w113],[w145,w55,w2,w146,w107,w113],[w55,w1,w20,w147,w56,w113],[w55,w1,w148,w20,w56,w113],[w55,w1,w20,w149,w56,w113],[w141,w55,w1,w20,w56,w131],[w150,w55,w1,w20,w56,w113],[w55,w1,w143,w20,w56,w131],[w55,w151,w1,w20,w56,w131],[w55,w1,w152,w20,w56,w131],[w55,w1,w2,w153,w56,w131],[w154,w55,w1,w2,w56,w131],[w155,w55,w1,w20,w56,w131],[w55,w1,w156,w20,w56,w131],[w157,w1,w2,w20,w56,w113],[w158,w1,w2,w20,w56,w113],[w19,w63,w111,w20,w107,w113],[w84,w33,w111,w20,w56,w113],[w0,w2,w20,w159,w56,w144],[w141,w0,w20,w160,w107,w113],[w141,w142,w0,w106,w20,w113],[w141,w161,w0,w106,w20,w107],[w141,w52,w106,w20,w107,w113],[w141,w0,w20,w162,w107,w113],[w142,w0,w106,w20,w163,w113],[w142,w161,w0,w106,w2,w20],[w121,w142,w0,w106,w20,w113],[w164,w142,w0,w106,w20,w113],[w122,w142,w0,w106,w2,w20],[w142,w0,w106,w2,w20,w165],[w166,w0,w106,w2,w20,w107],[w0,w106,w2,w167,w20,w144],[w52,w106,w143,w20,w107,w113],[w168,w111,w2,w20,w107,w113],[w169,w111,w2,w20,w107,w113],[w111,w2,w170,w20,w107,w113],[w111,w2,w20,w162,w107,w113],[w171,w111,w2,w20,w107,w113],[w142,w0,w172,w2,w20,w173],[w111,w172,w2,w20,w173,w107],[w161,w0,w1,w20,w147,w56],[w52,w1,w20,w147,w56,w113],[w166,w94,w0,w1,w20,w56],[w52,w1,w148,w20,w56,w113],[w174,w1,w2,w20,w56,w131],[w175,w106,w2,w20,w107,w113],[w175,w1,w2,w20,w56,w131],[w118,w19,w0,w20,w56,w113],[w118,w0,w106,w2,w20,w113],[w118,w63,w0,w1,w20,w113],[w0,w1,w2,w20,w176,w144],[w0,w1,w2,w20,w177,w56],[w178,w122,w0,w1,w20,w56],[w141,w122,w0,w1,w20,w56],[w179,w0,w1,w2,w20,w56],[w180,w52,w1,w181,w56,w113],[w178,w180,w52,w1,w56,w113],[w141,w180,w52,w1,w56,w113],[w180,w52,w1,w143,w56,w113],[w182,w183,w94,w0,w20,w113],[w182,w183,w0,w2,w20,w131],[w161,w0,w1,w20,w149,w56],[w52,w1,w20,w149,w56,w113],[w141,w52,w1,w20,w56,w131]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 22 [0x70df6a50df6750df,0x91f91f72f72fe1f9,0xffbe8f82ffb91f5d,0xea3fdb1bf5f92]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w121,w122,w0,w1,w20,w56],[w142,w19,w63,w0,w20,w113],[w123,w0,w1,w2,w20,w56],[w150,w52,w1,w20,w56,w113],[w52,w1,w143,w20,w56,w131],[w184,w1,w2,w20,w56,w131],[w185,w1,w2,w20,w56,w131],[w155,w122,w0,w1,w20,w56],[w155,w52,w1,w20,w56,w131],[w186,w0,w1,w2,w20,w56],[w52,w1,w156,w20,w56,w131],[w84,w111,w187,w20,w56,w113],[w84,w111,w188,w20,w56,w113],[w84,w111,w189,w20,w56,w113],[w108,w111,w1,w190,w20,w113],[w108,w111,w1,w191,w20,w113],[w192,w108,w111,w1,w20,w113],[w108,w111,w1,w193,w20,w113],[w182,w183,w194,w0,w20,w113],[w182,w183,w0,w195,w2,w20],[w182,w183,w196,w0,w20,w113],[w182,w183,w0,w2,w20,w197],[w164,w182,w183,w0,w20,w113],[w182,w183,w122,w0,w2,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 2 [0x91f72f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 104 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w55,w198,w199,w2,w20,w107,w113],[w55,w200,w2,w20,w56,w107,w113],[w145,w55,w198,w2,w20,w107,w113],[w55,w198,w2,w20,w173,w107,w113],[w55,w1,w2,w20,w56,w201,w113],[w55,w202,w1,w2,w20,w56,w113],[w203,w55,w1,w2,w20,w56,w131],[w55,w204,w1,w2,w20,w56,w113],[w55,w205,w1,w2,w20,w56,w131],[w55,w206,w1,w2,w20,w107,w113],[w40,w55,w199,w2,w20,w107,w113],[w55,w199,w172,w2,w20,w107,w113],[w55,w1,w207,w2,w20,w56,w113],[w55,w129,w106,w1,w20,w56,w113],[w55,w129,w1,w20,w56,w107,w113],[w84,w55,w129,w1,w20,w56,w113],[w108,w55,w129,w1,w20,w56,w113],[w208,w55,w106,w2,w20,w107,w113],[w55,w132,w1,w2,w20,w56,w113],[w94,w208,w55,w1,w20,w56,w113],[w208,w55,w1,w2,w20,w56,w131],[w55,w106,w2,w20,w107,w113,w209],[w55,w106,w1,w134,w20,w56,w113],[w94,w55,w1,w20,w56,w113,w209],[w55,w1,w134,w20,w56,w107,w113],[w55,w1,w2,w20,w56,w131,w209],[w55,w1,w2,w20,w56,w135,w113],[w84,w55,w1,w134,w20,w56,w113],[w108,w55,w1,w134,w20,w56,w113],[w210,w55,w106,w2,w20,w107,w113],[w55,w1,w2,w20,w56,w211,w113],[w210,w94,w55,w1,w20,w56,w113],[w210,w55,w1,w2,w20,w56,w131],[w55,w212,w106,w2,w20,w107,w113],[w55,w213,w1,w2,w20,w56,w113],[w94,w55,w212,w1,w20,w56,w113],[w55,w212,w1,w2,w20,w56,w131],[w214,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w215,w56,w113],[w55,w1,w2,w20,w216,w56,w113],[w161,w55,w1,w2,w217,w20,w56],[w55,w1,w2,w20,w218,w56,w113],[w219,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w220,w56,w113],[w161,w55,w1,w2,w221,w20,w56],[w55,w2,w20,w159,w56,w107,w113],[w222,w55,w1,w20,w159,w56,w113],[w40,w145,w55,w2,w20,w107,w113],[w40,w55,w2,w20,w173,w107,w113],[w55,w1,w2,w20,w56,w223,w113],[w40,w55,w1,w2,w56,w140,w113],[w55,w106,w2,w167,w20,w107,w113],[w55,w106,w2,w20,w107,w113,w165],[w224,w55,w106,w2,w20,w107,w113],[w161,w55,w106,w2,w20,w107,w113],[w141,w55,w106,w1,w20,w56,w113],[w55,w106,w1,w143,w20,w56,w113],[w55,w225,w1,w2,w20,w56,w113],[w55,w226,w2,w20,w56,w107,w113],[w55,w2,w20,w146,w56,w107,w113],[w145,w55,w172,w2,w20,w107,w113],[w55,w172,w2,w20,w173,w107,w113],[w55,w172,w2,w20,w173,w107],[w227,w55,w1,w2,w20,w56,w113],[w55,w1,w29,w2,w20,w56,w131],[w55,w1,w2,w20,w228,w56,w113],[w37,w55,w1,w2,w20,w56,w131],[w94,w55,w1,w167,w20,w56,w113],[w94,w55,w1,w20,w56,w113,w165],[w224,w94,w55,w1,w20,w56,w113],[w161,w94,w55,w1,w20,w56,w113],[w229,w55,w1,w2,w20,w56,w113],[w55,w1,w230,w2,w20,w56,w131],[w55,w1,w2,w20,w56,w231,w113],[w232,w55,w1,w2,w20,w56,w131],[w55,w1,w2,w20,w176,w107,w113],[w122,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w233,w56,w113],[w141,w55,w1,w20,w56,w107,w113],[w142,w55,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 104) (nx := stop_x_5) (decHints stop_P 251 [0xb2cdb71c9c72fb2c,0x40df17dbfb68b2cf,0xcdb70dfbcc12c312,0xe1f7dbfb68b2cfba,0xcfbac791fe1f72f2,0xb2a82f1840dfe1f9,0x1f2c3cbe8f82f1ac,0xc31f91f21f2c9c13,0xf1f5f9c92facfb1c,0x92f19c32ca3fcb92,0xf06f32c7b06ff8f2,0x17bcb27bf5f1cc21,0xacfbecec15bffbac,0xcb27b5c2cbfbc0fa,0xf23c3f3b3f23316f,0x8bcb61c6bf9ccb16,0xffbac68b2c2cacfb,0x9cfbacd3f36d3f6b,0xf3facfb5c26f1e3f,0xcfbc0ffbac104f9c,0x1c9ca2cbaf3fe3fa,0xf1f550df9cfb7db7,0x67bff1ffb2c661c6,0x2c2c772c2c7bdbfb,0xccc2c62c2cdb2cdb,0x9fcc12c3c50df112,0x5c14fcb9c12c3cb0,0x1cc2c11c0f19c32c,0xbfbc0f67bf0dfb0e,0xdba2fe3f36f21c2c,0x26f11ccb2fb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w55,w1,w2,w167,w20,w56,w131],[w55,w1,w143,w20,w56,w107,w113],[w55,w1,w2,w20,w56,w131,w165],[w55,w1,w2,w20,w56,w144,w113],[w55,w1,w2,w20,w56,w234,w113],[w224,w55,w1,w2,w20,w56,w131],[w161,w55,w1,w2,w20,w56,w131],[w55,w1,w2,w20,w235,w107,w113],[w55,w1,w2,w20,w107,w140,w113],[w55,w1,w2,w20,w56,w236,w113],[w55,w1,w2,w20,w56,w237,w113],[w238,w55,w1,w2,w20,w56,w131],[w55,w1,w2,w20,w56,w131,w236],[w239,w55,w1,w2,w20,w56,w131],[w55,w213,w1,w2,w20,w56,w131],[w55,w1,w240,w2,w20,w56,w131],[w241,w55,w1,w2,w20,w56,w131],[w55,w1,w2,w242,w20,w56,w131],[w55,w1,w2,w20,w56,w131,w237],[w243,w55,w1,w2,w20,w56,w131],[w122,w55,w1,w2,w20,w56,w131],[w55,w244,w1,w2,w20,w56,w113],[w55,w1,w2,w245,w56,w113,w165],[w224,w55,w1,w2,w245,w56,w113],[w55,w1,w2,w20,w246,w56,w113],[w55,w1,w2,w20,w56,w247,w113],[w55,w1,w2,w20,w56,w248,w113],[w84,w141,w55,w1,w20,w56,w113],[w84,w55,w1,w143,w20,w56,w113],[w55,w249,w1,w2,w20,w56,w113],[w55,w1,w2,w250,w56,w113,w165],[w224,w55,w1,w2,w250,w56,w113],[w55,w1,w2,w20,w251,w56,w113],[w55,w1,w252,w2,w20,w56,w113],[w55,w1,w2,w20,w253,w56,w113],[w141,w108,w55,w1,w20,w56,w113],[w108,w55,w1,w143,w20,w56,w113],[w55,w1,w254,w20,w146,w56,w113],[w145,w55,w1,w2,w146,w56,w113],[w55,w1,w255,w2,w20,w56,w113],[w256,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w257,w56,w113],[w161,w55,w1,w2,w20,w56,w258],[w55,w1,w2,w20,w56,w259,w113],[w55,w1,w2,w20,w260,w56,w113],[w261,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w262,w56,w113],[w161,w55,w1,w2,w263,w20,w56],[w264,w55,w1,w20,w176,w56,w113],[w55,w1,w265,w20,w56,w140,w113],[w161,w0,w1,w2,w20,w215,w56],[w161,w111,w1,w2,w217,w20,w56],[w214,w111,w1,w2,w20,w56,w113],[w84,w111,w2,w10,w20,w56,w113],[w0,w1,w20,w266,w56,w113],[w161,w0,w1,w2,w20,w218,w56],[w52,w1,w2,w20,w218,w56,w113],[w219,w52,w1,w2,w20,w56,w113],[w52,w1,w2,w20,w220,w56,w113],[w161,w111,w1,w2,w221,w20,w56],[w161,w267,w1,w2,w221,w20,w56],[w219,w111,w1,w2,w20,w56,w113],[w219,w267,w1,w2,w20,w56,w113],[w19,w111,w2,w20,w56,w107,w113],[w0,w1,w268,w20,w56,w113],[w33,w269,w1,w20,w56,w113],[w33,w111,w1,w20,w56,w113],[w84,w111,w2,w20,w39,w56,w113],[w222,w0,w20,w159,w56,w107,w113],[w145,w0,w2,w20,w159,w107,w113],[w0,w2,w20,w159,w56,w107,w165],[w161,w0,w2,w20,w159,w56,w107],[w0,w2,w20,w159,w173,w107,w113],[w222,w52,w1,w20,w159,w56,w113],[w222,w161,w0,w1,w20,w159,w56],[w40,w0,w2,w20,w176,w107,w113],[w40,w142,w0,w2,w20,w56,w113],[w40,w269,w2,w20,w56,w107,w113],[w40,w0,w2,w20,w56,w144,w113],[w40,w111,w2,w20,w56,w107,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 104) (nx := stop_x_5) (decHints stop_P 241 [0xf2f3f1cca2f21f2c,0xf24f32c5c7b24f46,0x17bcb27b04f1cc21,0xf1c77db0dfb1c0f1,0x7b0e60dd50dffbd3,0x17bcb27b5c17bcb2,0xccc131f19f21f2c3,0x2c3ec1cc21f29f32,0xf21f2c3cc134f56f,0x21f54f32c5ccc144,0x31a7b12cbac0f1cc,0x23cc7bcb231c12cb,0xbfb3a7b32cba7bcb,0xb27b2c1cb27b132c,0x60dff1f1cbdb0d1c,0xbcb2fc116f1c2cb2,0xb16f1266f139f127,0x1b0cdbcb9c8bcbc,0x8b8b30f0eab8b8b3,0x23b3f3c3f231b0c,0x276fed301fadcbcb,0x336c6cdc0eabadad,0xb64f5c338bdddc9b,0xf5b4dc1ddc5b64ff,0x602f74f6e0f6180d,0xc8b2b0dcb64e0f5b,0xb8cd0f6180df6b9d,0xed38c74fdc68bdc3,0x68b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w40,w0,w2,w20,w107,w140,w113],[w141,w0,w106,w167,w20,w107,w113],[w141,w0,w106,w20,w107,w113],[w142,w0,w106,w2,w167,w20,w113],[w142,w0,w106,w2,w20,w113],[w161,w0,w106,w2,w167,w20,w107],[w0,w106,w2,w167,w20,w107,w165],[w269,w106,w2,w20,w107,w113],[w0,w106,w143,w20,w107,w113],[w0,w106,w2,w20,w144,w113],[w224,w161,w0,w106,w2,w20,w107],[w161,w111,w106,w2,w20,w107,w113],[w111,w106,w2,w20,w107,w113],[w141,w0,w1,w20,w160,w56,w113],[w141,w161,w0,w106,w1,w20,w56],[w141,w52,w106,w1,w20,w56,w113],[w141,w0,w1,w20,w162,w56,w113],[w166,w0,w106,w1,w2,w20,w56],[w168,w111,w1,w2,w20,w56,w113],[w169,w111,w1,w2,w20,w56,w113],[w111,w1,w2,w20,w162,w56,w113],[w171,w111,w1,w2,w20,w56,w113],[w145,w0,w2,w20,w146,w107,w113],[w0,w172,w2,w20,w176,w107,w113],[w142,w0,w172,w2,w20,w56,w113],[w0,w172,w2,w167,w20,w173,w107],[w111,w172,w2,w20,w56,w107,w113],[w161,w0,w172,w2,w20,w173,w107],[w180,w270,w1,w2,w20,w56,w113],[w270,w1,w2,w20,w56,w131],[w0,w1,w167,w20,w147,w56,w113],[w0,w1,w20,w147,w56,w113],[w161,w94,w0,w1,w167,w20,w56],[w94,w0,w1,w167,w20,w56,w165],[w0,w1,w148,w20,w56,w113],[w94,w269,w1,w20,w56,w113],[w224,w161,w94,w0,w1,w20,w56],[w161,w94,w111,w1,w20,w56,w113],[w94,w111,w1,w20,w56,w113],[w174,w1,w2,w20,w56,w107,w113],[w0,w1,w2,w20,w271,w56,w131],[w0,w1,w2,w272,w20,w56,w113],[w273,w0,w1,w2,w20,w56,w131],[w161,w229,w0,w1,w2,w20,w56],[w122,w0,w1,w230,w2,w20,w56],[w175,w1,w2,w20,w56,w107,w113],[w274,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w275,w56,w131],[w118,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w276,w20,w56,w131],[w161,w0,w1,w2,w20,w56,w231],[w277,w0,w1,w2,w20,w56,w113],[w232,w122,w0,w1,w2,w20,w56],[w264,w0,w1,w20,w176,w107,w113],[w0,w1,w2,w20,w176,w107,w165],[w161,w0,w1,w2,w20,w176,w107],[w145,w142,w0,w1,w2,w20,w113],[w145,w269,w1,w2,w20,w107,w113],[w145,w0,w1,w2,w20,w144,w113],[w145,w111,w1,w2,w20,w107,w113],[w122,w278,w1,w2,w20,w56,w113],[w278,w1,w2,w20,w233,w56,w113],[w180,w279,w1,w2,w20,w56,w113],[w180,w280,w1,w2,w20,w56,w113],[w122,w0,w1,w2,w20,w56,w281],[w122,w0,w1,w2,w20,w233,w56],[w122,w280,w1,w2,w20,w56,w113],[w122,w0,w1,w2,w167,w20,w56],[w224,w122,w0,w1,w2,w20,w56],[w180,w282,w1,w2,w20,w56,w113],[w180,w0,w1,w181,w20,w56,w113],[w283,w0,w1,w2,w20,w233,w56],[w178,w180,w0,w1,w20,w56,w113],[w182,w0,w2,w20,w233,w56,w113],[w0,w1,w20,w233,w284,w56,w113],[w178,w0,w1,w20,w233,w56,w113],[w0,w1,w2,w20,w233,w56,w165],[w161,w0,w1,w2,w20,w233,w56],[w183,w0,w1,w2,w20,w233,w113],[w141,w180,w0,w1,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 104) (nx := stop_x_5) (decHints stop_P 314 [0xf5b666b780dfd3f4,0xe8c61fb2fab8c84,0xb8c8c94fe3fc2fab,0xf5abab61f5d5d8ca,0xfe2fb2fd2fd0f00,0xc86f49ff2f800f8d,0xf00fd0f00f26fece,0xf4e2fa4f00fd0fd0,0x3fb4fa4f5de2f61,0xe9bdcdc50fdcdc11,0x8c50f8c8cf3fc4f4,0xf0eab8c9b8cab8c,0x50fdcdcc0f9b04fc,0x3f9bdc2e9b889bdc,0x6fed196fb4f0e9b0,0x13fede4f11d4feda,0x1e5c23fed5ceded,0x11f2bc2f61f084f,0xa6f201ffbb4f94f2,0x1f213fafbd4f201f,0xdf5bf1f423f201f0,0xb3b1b68d6b466c80,0xf81b5dbc812fd0f9,0x2c22f7b22fdbed12,0xc0b40fab1e1a1b68,0xd09f201dff4f30f7,0x8bfb6f5df4f5f4f5,0xdc0e196fb6f1114f,0xcbcab33f1733f6c2,0xb43f01f205f0b6cb,0xb42b90ca43f10ca7,0xabbb59fc6f801df4,0x8d5b0b42b99b9beb,0xf669f15f68d8d8c,0x1d15fdc68bdc51dd,0x2790df3c7b68bed1,0x96f25f10ca10ca3c,0x6f63fa1f50c53f0c,0x1b25f79f7b210ca9,0x8c6bd6f1b53f60f2,0x53f1d8c0b5b2b6b0,0x21d5b01b0c63f1b,0x89f1ba1f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w180,w269,w1,w2,w20,w56,w113],[w180,w0,w1,w143,w20,w56,w113],[w180,w111,w1,w2,w20,w56,w113],[w182,w183,w0,w2,w20,w107,w113],[w182,w142,w0,w2,w20,w56,w113],[w182,w0,w2,w167,w20,w56,w131],[w142,w0,w1,w20,w163,w56,w113],[w0,w1,w167,w20,w163,w56,w131],[w0,w1,w167,w20,w149,w56,w113],[w141,w142,w0,w1,w20,w56,w113],[w141,w161,w0,w1,w20,w56,w107],[w141,w0,w1,w167,w20,w56,w131],[w0,w1,w20,w149,w56,w113],[w141,w52,w1,w20,w56,w107,w113],[w141,w0,w1,w20,w56,w131],[w183,w142,w0,w1,w2,w20,w113],[w183,w0,w1,w2,w167,w20,w131],[w142,w161,w0,w1,w2,w20,w56],[w121,w142,w0,w1,w20,w56,w113],[w164,w142,w0,w1,w20,w56,w113],[w122,w142,w0,w1,w2,w20,w56],[w142,w19,w0,w2,w20,w56,w113],[w142,w63,w0,w1,w2,w20,w113],[w142,w0,w1,w2,w20,w56,w165],[w142,w0,w1,w2,w20,w173,w113],[w166,w0,w1,w2,w20,w56,w107],[w0,w1,w2,w167,w20,w56,w144],[w0,w1,w2,w167,w20,w56,w237],[w269,w1,w2,w20,w56,w131],[w52,w1,w143,w20,w56,w107,w113],[w150,w0,w1,w20,w56,w113],[w0,w1,w143,w20,w56,w131],[w161,w0,w1,w2,w20,w56,w234],[w285,w111,w2,w20,w56,w107,w113],[w286,w111,w1,w2,w20,w107,w113],[w122,w111,w1,w2,w20,w56,w113],[w161,w111,w1,w2,w20,w56,w131],[w287,w111,w2,w20,w56,w107,w113],[w288,w111,w1,w2,w20,w107,w113],[w289,w111,w1,w2,w20,w56,w113],[w63,w111,w1,w2,w20,w107,w113],[w111,w1,w2,w20,w173,w107,w113],[w111,w1,w2,w20,w56,w131,w113],[w111,w1,w2,w20,w56,w131],[w285,w286,w0,w2,w20,w107,w113],[w280,w1,w2,w20,w56,w131,w113],[w0,w1,w2,w20,w153,w56,w131],[w154,w0,w1,w2,w20,w56,w131],[w122,w0,w1,w240,w2,w20,w56],[w0,w1,w2,w20,w290,w56,w131],[w0,w1,w2,w291,w20,w56,w131],[w241,w122,w0,w1,w2,w20,w56],[w182,w0,w2,w242,w20,w56,w131],[w0,w1,w242,w20,w292,w56,w131],[w155,w0,w1,w242,w20,w56,w131],[w155,w0,w1,w20,w56,w131],[w183,w0,w1,w2,w242,w20,w131],[w122,w0,w1,w2,w242,w20,w56],[w0,w1,w2,w242,w20,w56,w237],[w293,w1,w2,w20,w56,w131],[w0,w1,w156,w20,w56,w131],[w243,w122,w0,w1,w2,w20,w56],[w122,w280,w1,w2,w20,w56,w131],[w280,w1,w2,w20,w56,w131],[w269,w1,w2,w20,w245,w56,w113],[w0,w1,w2,w20,w246,w56,w165],[w111,w1,w2,w20,w245,w56,w113],[w161,w0,w1,w2,w20,w246,w56],[w294,w0,w1,w20,w246,w56,w113],[w111,w1,w2,w20,w56,w295,w113],[w84,w141,w161,w0,w1,w20,w56],[w84,w166,w0,w1,w2,w20,w56],[w296,w111,w1,w2,w20,w56,w113],[w84,w297,w111,w2,w20,w56,w113],[w298,w111,w1,w2,w20,w56,w113],[w84,w299,w111,w2,w20,w56,w113],[w84,w300,w111,w2,w20,w56,w113],[w269,w1,w2,w20,w250,w56,w113],[w0,w1,w2,w20,w251,w56,w165],[w111,w1,w2,w20,w250,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 104) (nx := stop_x_5) (decHints stop_P 243 [0xf8b411ae6f7b21a1,0xbb06b8cd0f671ff6,0xb2b6bbb71f40fbc,0xbcd1fabbcd2f1b5b,0x3f30f7c0bab40fab,0xbb2f1ba1f000b2b7,0xfabbc61f6a1f73f1,0xf83fa1fab30f7c40,0xf0c2f83f273f5d36,0xf5da2f35fdb35f89,0xf71feb5b1d0d0fa1,0xc0be2f1b5eb30fd1,0xb6b2bf2f1b45f1d8,0xf2b86f45f549f6c5,0xf1b93fd0f2b93fd0,0x4c12fd0f51ba4f32,0xd03fb6f1bb4f632f,0xf2c4f1163f5d32f5,0x6f99f7b07fe6f699,0xbfed396f624f07f4,0x72ed01167bfed166,0xb22fed276fed72ed,0x156f6180df4117bd,0x55f1bc34fbcab17f,0xc3b9b9beb5abbb3b,0xcabbc7d71fbb40fb,0x30f7c40fabbcd1fb,0xb565f5d44f27f65f,0x5d65f530fd1f71fe,0x6f37f54f47f1137f,0x1b0ca1eb1b1a0e19,0xf9bf57ffb11dab0b,0xa31bbb3aa9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w161,w0,w1,w2,w20,w251,w56],[w301,w0,w1,w20,w251,w56,w113],[w111,w1,w302,w2,w20,w56,w113],[w141,w161,w108,w0,w1,w20,w56],[w141,w108,w52,w1,w20,w56,w113],[w166,w108,w0,w1,w2,w20,w56],[w303,w111,w1,w2,w20,w56,w113],[w304,w108,w111,w1,w2,w20,w113],[w305,w111,w1,w2,w20,w56,w113],[w306,w108,w111,w1,w2,w20,w113],[w108,w111,w1,w2,w20,w87,w113],[w108,w111,w1,w2,w20,w307,w113],[w308,w108,w111,w1,w2,w20,w113],[w52,w1,w254,w20,w146,w56,w113],[w111,w172,w1,w2,w20,w173,w56],[w309,w0,w1,w20,w56,w113],[w111,w1,w189,w20,w56,w113],[w161,w0,w1,w2,w20,w257,w56],[w256,w111,w1,w2,w20,w56,w113],[w161,w111,w1,w2,w20,w56,w258],[w0,w1,w20,w310,w56,w113],[w161,w0,w1,w2,w20,w260,w56],[w52,w1,w2,w20,w260,w56,w113],[w261,w52,w1,w2,w20,w56,w113],[w52,w1,w2,w20,w262,w56,w113],[w161,w111,w1,w2,w263,w20,w56],[w161,w267,w1,w2,w263,w20,w56],[w261,w111,w1,w2,w20,w56,w113],[w261,w267,w1,w2,w20,w56,w113],[w175,w106,w1,w2,w20,w56,w113],[w84,w175,w1,w2,w20,w56,w113],[w108,w175,w1,w2,w20,w56,w113],[w0,w1,w311,w20,w56,w113],[w192,w269,w1,w20,w56,w113],[w192,w111,w1,w20,w56,w113],[w264,w52,w1,w20,w176,w56,w113],[w264,w161,w0,w1,w20,w176,w56],[w182,w183,w0,w312,w2,w20,w113],[w182,w183,w0,w2,w20,w313,w113],[w182,w0,w2,w167,w20,w56,w197],[w182,w183,w142,w0,w2,w20,w113],[w183,w0,w1,w195,w2,w167,w20],[w314,w0,w1,w20,w56,w113],[w111,w1,w187,w20,w56,w113],[w111,w1,w190,w20,w56,w113],[w111,w1,w188,w20,w56,w113],[w111,w1,w191,w20,w56,w113],[w111,w1,w193,w20,w56,w113],[w52,w1,w265,w20,w56,w140,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 104) (nx := stop_x_5) (decHints stop_P 144 [0xb9f1c37c8c0b1b0c,0xb0d4d95f85f1c75f,0xabadadabab22f5cc,0x5cdbdb33ad80f30f,0xf7c8b8b011b0ca9f,0x121b0c7c7c8b8b40,0xbdcbcb01239f166f,0x6cdc7cbdbd05f1ed,0xfc118bdddc4c111e,0x8b48b8d2b9ccb85f,0xabfd9f8b9667fc9f,0x8bd0fbbabf40fbc6,0xfd1feb67f687f77f,0xd40f7cbdbd7c7c30,0x7f5cad550df33bd5,0x3bdd50dfb9ffc115,0x275ffc119bf5c223,0xb90fdbdb95ffc112,0x9cc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 369 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w55,w1,w2,w20,w315,w113],[w55,w316,w1,w2,w20,w113],[w55,w1,w317,w20,w56,w113],[w318,w55,w1,w20,w56,w113],[w55,w1,w319,w2,w20,w56,w113],[w55,w198,w199,w1,w2,w20,w56,w113],[w55,w200,w1,w2,w20,w56,w113],[w55,w198,w2,w20,w56,w107,w113],[w145,w55,w198,w1,w2,w20,w56,w113],[w55,w198,w1,w2,w20,w173,w56,w113],[w19,w203,w55,w1,w20,w56,w113],[w203,w55,w1,w2,w20,w56,w107,w113],[w63,w203,w55,w1,w20,w56,w113],[w55,w320,w2,w20,w56,w113],[w55,w321,w2,w20,w56,w113],[w55,w1,w2,w20,w322,w113],[w55,w1,w2,w323,w20,w113],[w55,w1,w2,w20,w56,w324],[w55,w1,w2,w325,w20,w56],[w55,w205,w1,w2,w20,w56,w107,w113],[w55,w326,w2,w20,w56,w113],[w55,w327,w2,w20,w56,w113],[w55,w1,w328,w20,w56,w113],[w329,w55,w1,w20,w56,w113],[w55,w1,w2,w20,w56,w330,w113],[w55,w206,w1,w2,w20,w56,w113],[w40,w55,w199,w1,w2,w20,w56,w113],[w55,w199,w1,w2,w20,w107,w113],[w55,w199,w172,w1,w2,w20,w56,w113],[w55,w331,w2,w20,w56,w113],[w55,w332,w2,w20,w56,w113],[w55,w1,w333,w20,w56,w113],[w55,w129,w1,w20,w56,w113],[w55,w1,w2,w20,w334,w113],[w55,w335,w1,w2,w20,w113],[w208,w55,w106,w1,w2,w20,w56,w113],[w208,w55,w1,w2,w20,w56,w107,w113],[w84,w208,w55,w1,w2,w20,w56,w113],[w108,w208,w55,w1,w2,w20,w56,w113],[w55,w106,w1,w2,w20,w56,w113,w209],[w55,w1,w2,w20,w56,w107,w113,w209],[w84,w55,w1,w2,w20,w56,w113,w209],[w108,w55,w1,w2,w20,w56,w113,w209],[w55,w336,w2,w20,w56,w113],[w337,w55,w2,w20,w56,w113],[w55,w1,w134,w20,w56,w113],[w338,w55,w1,w20,w56,w113],[w55,w1,w2,w20,w339,w113],[w340,w55,w1,w2,w20,w113],[w210,w55,w106,w1,w2,w20,w56,w113],[w210,w55,w1,w2,w20,w56,w107,w113],[w210,w84,w55,w1,w2,w20,w56,w113],[w210,w108,w55,w1,w2,w20,w56,w113],[w55,w212,w106,w1,w2,w20,w56,w113],[w55,w212,w1,w2,w20,w56,w107,w113],[w84,w55,w212,w1,w2,w20,w56,w113],[w108,w55,w212,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w341,w113],[w342,w55,w1,w2,w20,w113],[w55,w343,w1,w2,w20,w56,w113],[w344,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w217,w20,w56,w113],[w161,w55,w1,w2,w10,w20,w56,w113],[w55,w345,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w346,w56,w113],[w55,w1,w2,w221,w20,w56,w113],[w19,w55,w1,w29,w20,w56,w113],[w232,w19,w55,w1,w20,w56,w113],[w161,w19,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w347,w113],[w348,w55,w1,w2,w20,w113],[w55,w1,w31,w20,w56,w113],[w33,w55,w1,w20,w56,w113],[w55,w1,w2,w20,w349,w56,w113],[w55,w1,w2,w20,w159,w56,w113],[w40,w55,w2,w20,w56,w107,w113],[w40,w145,w55,w1,w2,w20,w56,w113],[w40,w55,w1,w2,w20,w173,w56,w113],[w55,w106,w2,w20,w107,w113],[w55,w106,w1,w2,w167,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 2030 [0xfb00fb1e25ea19ea,0xe23e11e23e71e100,0xafbbea1e11e71e11,0x1c1e2fb1c2cfb1e,0x70fb0fb1e21e701c,0xe31e21e31e75e21e,0xacaccc9e2de35e20,0xb2d2acdbac2edbcc,0xcb8bcb2dcb22e32c,0xe32dcbdbcb9ccb9c,0x5e3db2db29c2ac24,0x8b9cacac9c2e310f,0x37ac9cac9caddbdb,0xba73a3a377337a7a,0xbcb2373310f3363d,0x331c111c7bfb602c,0x31c1311fb2c7cc67,0x77fb0e73a3ae1ffb,0xcb2dcb4d2aa7337a,0xb1c111c7b33022db,0xfb20f72f66dbdb7f,0x9caae1f2c1e361e7,0x2c1cfb3d1cfb332c,0xc332320d2c72f2c3,0xe32c82f3fb3091f2,0x12cfb3131fb2c770,0xc11cfbe8ffb91f1c,0xb8b2e22d782ffb31,0xb23322dbdb90f2d8,0xd90fcb22db9c2cbc,0xf92fa1acc19c2c34,0x22d7f5f2d24d4d90,0xdbdb228b8b4d2d0e,0x22db11cbcb22c0e2,0xfe35ea37ea4d4dcb,0xcb7ea5e71e09e200,0x2cfb0fb0fb1e25ea,0x1e22d6e21e72cfb,0x1e25ea17ea5e71e,0xe23e11e21e71e11e,0xacbbea1e11e71e11,0x1c0dcc1c22d1e21e,0x701c01c9e21e71e0,0x22d1e25ea7b9ea5e,0x7b7b79c0d4d9c1e0,0x1e072e22d5e20227,0xbbea77b7b777b7b7,0xd9c1e01e71e21eac,0xc31e05e79e29c0d4,0xf2d24da3f112cc12,0x200fe37ea37ea7f8,0x7ea7e701c0e01c9e,0xfb0fb0fb1e25eafb,0x1c9e21e71cfb2c,0x2c5e24e15e25e71c,0xc2cac2c1e1ac2cac,0xedb1e11e21e11e2a,0xcb0dcb2cb2d21e11,0xcb22e18bcb2dcb2c,0x24e12c2ac22dcbdb,0x2e1ac2cac2cdb2db,0x8b1e1ac2cac2c10f,0xe7a7a173e1bddbdb,0xdb72c3fb3fb10f10,0x71c7b6016cb2cb21,0x1a0e1711a71a1a16,0xf2fb33fb1e71c71a,0xb11022dbcb2dcb90,0x3d06f71caa7117a7,0xbac0e71c6766dbdb,0x1b3ffb32c1c1311f,0x3dfb1caa11e1fcc1,0xfcc1cc110d0dfb1c,0x3f11cb3fcc9c9c06,0xfb771e1011212ccc,0xc3f1c1fb3fb1cd3f,0xe09e2de35ea37ea7,0xb1e25eafb7ea5e71,0x1e72cfb2cfb0fb0f,0xeacb7ea5e71e09e2,0x79c0d4d9c1e01e25,0xa07ea5e71e09e21e,0x3f26fe3f1e0de27e,0xe702e71e01e704ff,0xe11e01e25ea17ea1,0x1e11e21e11e21e71,0x1c1ea1cbea1e11e7,0x701c01c1e2cc1ccc,0xe75e21e71e01e21e,0xfe3f9cfb3fbaaca1,0xf4d2c3f1f1c1740d,0x9fa1acc1940df26,0xa1cca736f14f2f1f,0xcacc131ff3f0dfb3,0xc40df04f9c2c3a32,0xfba2fac7b7bfb1c1,0x232ca2f11c9c46f3,0x7b29f1cc4d19f24f,0x3fbcc17b117b156f,0x2c2c37b31cc0d34f,0xe7b5e711c9c44f3,0xdfb0dfb77b7b2e7,0xb72cfb2cfb6fb6fb,0x2cdb0ddb0ddb77b7,0x62c2c677b7b70d2c,0x2fe377b7b777b7b7,0xb77b7b2e70e31e70,0xc77b7b7dbacac2ed,0x7b777b7b7ccacacc,0x6f1e69e27b7e277b,0x77b7b744f34f19f4,0xb7b777b7b71e69e2,0xb0dcb0dcb2cb7277,0xb9ccb9ccbdbcbdbc,0x720e7b7271e277bc,0xd9c60d60d727b272,0xc669c77b7b79c0d4,0xb6e77b7b777b7b79,0xc9cdb77b7b2e70e7,0xccccc1ccc6cc6db9,0xc9cdb9cdb77b7b71,0x61c77b7b71c9c9c1,0x177b7b777b7b71c6,0x77b7b70e15e702fe,0xac2cac2cac2cac2c,0x77b7b71edb77b7b7,0xf97ffbaaca77b7b7,0x9fa1acc1a7f2c354,0xcca7b76f66f254f3,0x1b7f3a2caecfb31a,0xcc32c64f7ac7fb1c,0x2f84f264f71174f1,0xc2c3733fbcc1717b,0xbacfb7e24e17e211,0xacdbfb1e1ac8bfb8,0x11e23e11e2dbacfb,0x2cfb1e21e11edb1e,0xc2c1c2c1c1e2fb1c,0xb5e2fb9e22c1c2c1,0x2dbfbdbfbccfbccf,0x31edb0e2db228b2e,0xca22aa33a33221e,0x7b7bdb1c111c0c33,0xcbcb24e310f332db,0x7b7b61f1c111c332,0xbcb10f1e38b33c2f,0x3e30edb33dbadbac,0x4f00ecb2cb23310f,0xfdb331c111c061f9,0xf63361f16f9c9cd2,0xa2cb2e2fb2cb27d2,0xcb8b0ca332d3a22a,0xdb7b7bdb1c111c0c,0x8b2db8b220f90f22,0x32fbfb8b8b2ecb8b,0x8bcbcb8b20f90f32,0xbcb8b2d32d3238b2,0x2f7b7be2f1c111cc,0xbcbcbdbadbadbdbf,0xbfb20f90f32321ed,0xcb2ddb3db232d32f,0x1c0f2f49f0cbdbdb,0xc2c86fdbcbcb1c11,0x90f2d8b8b22d1e22,0x4d90f33cb0e2dbdb,0x33222d22db9c2cb2,0x8b8b1e2cb29c28b2,0xf22cb2dbdb90f2d,0xfcbf2f6cb8bdb4d9,0xe0fb8b86f72cb16,0xb0dfb1e04e12e0fb,0xfb1e100fb00fb0df,0xd63e11e06acfbac6,0x1c1e11e01e10d60,0xc2c1cfb1c2cfb01c,0xc1c2c1c01c01c2c1,0xe00efb1e0fb00fb2,0xb0fb0fb0dfb9cfb1,0x9c69c61e0ccfbccf,0x35e20e31e21e31e0,0xedbccacaccc9e2de,0x38bcb2dcbacdbac2,0x9ccb8bcb2dcb8b2e,0xc4e32dcb2dcb9ccb,0x3ad8bad8b9cacac9,0x9cacac9c2e310f5e,0xac9cac9cad8bad8b,0x550df66fba6a0e36,0x2363310f3363e363,0x11c66fb7b67cb2cb,0xafbfb66cccc331c1,0x63fb664d20f663a3,0xfb6fb20fa4f306fb,0x7cb2b4f22d4dcb26,0xfbfb1c111c6637b3,0xb3d1cfb332c9c0e3,0xf2c33a4f2c32c1cf,0xc338b38b0d2c30b3,0xe32cc4f3fb3003f2,0x32c1c1ac311fb660,0xfba6ffbac03f2cfb,0xd4f2cc4ffb31c11c,0x4d3dfbac10facfb0,0xfa2ff1f4e14d9c9c,0x3dfb10f9cfb64f54,0x1ac3dfb10facfb9c,0x10facfbac3dfb13d,0xd9c4d3e19c4d9c4d,0xf23f13fe4f1e19c4,0xffb30fbacfb3e112,0x1c122f9ce4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w55,w106,w1,w2,w20,w56,w113,w165],[w224,w55,w106,w1,w2,w20,w56,w113],[w161,w55,w106,w1,w2,w20,w56,w113],[w55,w350,w1,w2,w20,w56,w113],[w55,w172,w2,w20,w56,w107,w113],[w55,w1,w29,w2,w20,w56,w107,w113],[w37,w55,w1,w2,w20,w56,w107,w113],[w55,w1,w93,w20,w56,w113],[w94,w55,w1,w20,w56,w113],[w55,w1,w230,w2,w20,w56,w107,w113],[w232,w55,w1,w2,w20,w56,w107,w113],[w145,w55,w1,w2,w20,w107,w113],[w180,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w167,w20,w56,w107,w113],[w55,w1,w2,w20,w56,w107,w113,w165],[w224,w55,w1,w2,w20,w56,w107,w113],[w161,w55,w1,w2,w20,w56,w107,w113],[w55,w1,w2,w20,w173,w107,w113],[w55,w1,w2,w20,w56,w131,w113],[w55,w1,w2,w20,w56,w131],[w351,w55,w1,w2,w20,w56],[w55,w352,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w245,w56,w113],[w55,w1,w2,w20,w56,w295,w113],[w84,w55,w1,w2,w167,w20,w56,w113],[w84,w55,w1,w2,w20,w56,w113,w165],[w224,w84,w55,w1,w2,w20,w56,w113],[w84,w161,w55,w1,w2,w20,w56,w113],[w55,w353,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w250,w56,w113],[w55,w1,w302,w2,w20,w56,w113],[w108,w55,w1,w2,w167,w20,w56,w113],[w108,w55,w1,w2,w20,w56,w113,w165],[w224,w108,w55,w1,w2,w20,w56,w113],[w161,w108,w55,w1,w2,w20,w56,w113],[w55,w1,w226,w2,w20,w56,w113],[w55,w1,w2,w20,w146,w56,w113],[w145,w55,w172,w1,w2,w20,w56,w113],[w55,w172,w1,w2,w20,w173,w56,w113],[w55,w172,w1,w2,w20,w173,w56],[w354,w55,w172,w1,w2,w20,w56],[w55,w1,w2,w20,w355,w113],[w55,w1,w2,w20,w356,w113],[w357,w55,w1,w2,w20,w173,w56],[w55,w358,w1,w2,w20,w56,w113],[w55,w1,w189,w20,w56,w113],[w55,w359,w1,w20,w56,w113],[w55,w1,w2,w20,w360,w56,w113],[w63,w55,w1,w29,w20,w56,w113],[w55,w361,w2,w20,w56,w113],[w55,w362,w2,w20,w56,w113],[w55,w1,w2,w20,w363,w113],[w55,w1,w2,w80,w20,w113],[w55,w1,w2,w20,w56,w364],[w55,w1,w2,w365,w20,w56],[w55,w2,w98,w20,w56,w113],[w57,w55,w2,w20,w56,w113],[w55,w366,w1,w2,w20,w56,w113],[w367,w55,w1,w2,w20,w56,w113],[w161,w55,w1,w2,w20,w56,w87,w113],[w55,w1,w2,w20,w56,w258,w113],[w55,w368,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w369,w56,w113],[w55,w1,w2,w263,w20,w56,w113],[w232,w63,w55,w1,w20,w56,w113],[w161,w63,w55,w1,w2,w20,w56,w113],[w55,w370,w2,w20,w56,w113],[w371,w55,w2,w20,w56,w113],[w55,w1,w2,w20,w372,w113],[w373,w55,w1,w2,w20,w113],[w55,w2,w20,w374,w56,w113],[w375,w55,w2,w20,w56,w113],[w55,w1,w376,w20,w56,w113],[w192,w55,w1,w20,w56,w113],[w55,w1,w2,w20,w56,w377,w113],[w55,w1,w2,w20,w176,w56,w113],[w55,w2,w20,w378,w56,w113],[w182,w55,w2,w20,w56,w113],[w55,w1,w20,w163,w56,w113],[w141,w55,w1,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 2270 [0xfb13fac7b7bfbb1f,0xb7bac7b11c9cf4f3,0xbacacfb950df23ff,0x2a33a2e1331112ff,0xfa11a0c110c2cbcb,0x2cb6f201df7b7b74,0x8bf2c9c37c3f2c33,0xe32c1cfb3d1cfb2c,0x3f2c33db3db0d2c0,0x2c43f05f2c3fb363,0x4d90f2c377b0e32c,0x2d24d801df112cc1,0x112cc12c39cdbc6f,0x2e3db15f2d24d59f,0x2e321e32e25e12e2,0x11e21e3db31e138b,0xb11edb8b2e12e22e,0xb1e32dcb2dcb1e1d,0xcb2dcb1e12dcb2dc,0x6f24f14f4e11e32d,0x1e11e31e11e384f6,0x31e163fa1f53f25f,0x2d279f112cc14d2c,0x89f112cc12c37d6f,0x17be6f2d24d4d90f,0xd0dfb1c3dfb1c0e,0x191fccf6fcc1cc11,0xf11c03fcc9c9c101,0x61e10118b18bcc33,0x3e12cbcb21e30e16,0x1330e173f7b7b71f,0x5fdb83f4de4f2c31,0x5c745f35f110cc12,0x4d93f53fdb32c13f,0x317b199f7b32f1cc,0xb23f07f117bcc12c,0xc32cc0f7b17fa1fd,0x63fdb12f61171f1c,0xcc65f1182fcc755f,0xd1cfbc4fcc9c9c17,0x43f05f2c11c1cfb3,0xf11db1db0d0dcc2c,0x1177b3e1cc16cc27,0x6f29f36f74fa37fa,0xd6fcb2cb25e3b2f7,0x1f047f021fe6f21f,0x7e155f17f32f45f7,0x1f8f21f21ff5f1e3,0xe3b9fa9f9bf57f4e,0x15f21fc6f1e31e15,0xf85f21f75f1e121f,0x9f67fc9f95f1e121,0x7b72e377b77b1e1d,0xe372e177b77b77b7,0x1e1365e375e12e72,0xe1fbfb1166e11edb,0x10c2cbcb2fbaafb1,0xcc7b7babfa11a0c1,0xc13fb30efb2e1cc1,0x87f77f1e1cb2cb2c,0xfa11cc7b7be9f1e1,0xfb3fb3fbcc1ccabb,0x1cc0cbf0cb2cb2fb,0xc1c7f0dfb301cc6e,0xfbc1fcc17b1077fc,0x317bcc11cc0ddbf3,0x50dfcc1cc1087ffb,0xb2a11a1c1c4e3fbf,0xfbaa1c0c330c2cbc,0xe32c32c7b7b631df,0xc33cb2cb22c31315,0xffb111cd7ff9f1c1,0x32caebfa2c7b7b0a,0x2cbcb2332c31310e,0xc331c11fb02c1af0,0xfbf9c2c3032c31c1,0xc5c2c37b30f9f1c1,0x37b2c311c9c0cf32,0xc0f32c2c30d7f1c1,0xe7fb7fb7fb0e711c,0xfb6f66dbdb7a7ba2,0x2dcb4dcb22db7720,0xa31c111c0cfb60c2,0x6fb4d20f2efb663a,0xf8bf637b37676fb,0xb2cb21cf20d0d662,0xc66e7f6fbfb2d4dc,0xffb2c37b7b31c111,0x1c10e7ffb3fb1c2a,0xfb31c1311fbcc33f,0xe131e72c2c1e705f,0xcc2cdb2c2c112c30,0xc2c43f2c2c32ccc3,0x372c0e72ccc2cdb2,0x7b777b7b772c770e,0xe2ccc2cdb2c117b,0xfb77b7b74e17e7cc,0xac6fb6acfb0dfb0d,0xb0ddb777b7b771e1,0x71e177b7b73e10dd,0x70e7b5e73e177b7b,0xb0dfb9cfb77b7b2e,0x71cfb2cfbccfbccf,0xc1c9cdb9cdb77b7b,0xc2c1c77b7b71c2c2,0x777b7b777b7b71c2,0x7b7b0e70e17ac72c,0x2cdb2c2c332ccc77,0xe72e37337b7b2ccc,0x330c2cbcb2a1e3a0,0x63db7aa71c111c0c,0xcbcbdb1e37310f33,0xedb9cacac9c0e32d,0xb2d2e310f9e3db31,0xb2dcb9ccb9ccb2dc,0xbad9cacac9ccbdbc,0x1e2ac9cac9caddbd,0xc9e39e21e35e24e3,0xcdbac2edbccacacc,0xe361e3636bf3e36a,0xac33cb2cb26310f3,0xb7b7b61c111c66ac,0x228b8b22d4d2d22f,0x4d4d2c2cb0e2dbdb,0xcbcb01e32db11cb2,0xcb000fe35e00e30,0xcb6cb6cb9ccb9ccb,0xb00fbac9cac9c5e0,0xfb5e00ecb0cbcb0f,0x2cfb0fb0fb0dcbcb,0xcb0cb06fb6fb2cfb,0x6cb62dcb2ccb8b9c,0x2e02c9c2c9c5e0cb,0xbcb2c1e04e10cbcb,0xc2cac2c1e11e00dc,0xcb6cb63e1cb0cb0a,0xcbcb2e01e11e01e1,0xd1e00ecb1c001c0,0xdcc1c0d2dcbcb8b,0xb1ccc0dcc0d1e01c,0xb6cb6cb0cb0cb9cc,0x1e061c61c01c01cc,0xe70e7b77cb7cb2e7,0x2dcbcbdb0d77b7b2,0x7b79c0d4d9c1e00d,0xbdb9ccb0e0cb077b,0x7cb7b7b772dcb9cc,0x77b7b777b7b71e0,0x1e00ecb2e0cbcb2e,0xe060d60d0dcbcb0d,0xbdbcbdb9c0d4d9c1,0xcb9ccb9ccb0cb0c,0xe31e21e09c669c1e,0xc1c9e3be23e37e24,0xb1c1edb8b1cac8ba,0xccfb5e2dbac1cacd,0xdbfb1cfb2cfbccfb,0xe28bae2fb5e2dbfb,0xdb1c2c2c1c0e2db3,0xe122112c1c2c1c1e,0xc110ca22afb33fb1,0xf1db7b7bdba11a0,0xcbcb2fb33fb1e121,0x241df7b7ba5f3e12,0xf0e18bcbcb10f0e1,0xba1172cf611a5f16,0x3fb3fb10f10edbad,0xecb2cb21db2c2c,0x25e12cfdba5f03af,0xfb33fb1c2cb2e2cb,0xccb8b0ca112d1a2,0x3d4ddb7b7bdb2aa2,0x2ecb8b8b2db228b2,0xcbcb8b3d4d3fb3fb,0xd8b8b12d1218b28b,0xf21121c1ccbcb8b2,0xadbdbf7f7b7b541d,0x3fbdbdbcbcbdbadb,0x12d12ccdb3d4d3fb,0xdbcbdbdb2ddb1db2,0x21120f7f3cf0cbdb,0x2d21c1c4afdbcbcb,0xd22cb2118b22c0e2,0xcb2dbdb228b8b4d2,0xf7f6cb8bdb4d4d22,0xe78b4af72cb16fcb,0xb7b2e70e7b7cbcb2,0x6fb6fb0dcbcbfb77,0xdb77b7b72cfb2cfb,0xcb2ccbdb9ccbdbcb,0xc2c2c9ccb7b7b72d,0xfe377b7b777b7b79,0x7b2e70e37cbcb704,0xccb9ccbdbcbdb77b,0xacac9ccb7b7b7cb9,0x3e77b7b777b7b79c,0x7b7b2e70e7b7cbcb,0xc0d0d2dcbcbdb0d7,0x7b71c0dcc1ccc0dc,0xccb1ccbdbcbdb77b,0x1c661ccb7b7b7cb9,0x4fe177b7b777b7b7,0xb7b70e17cbcb2e70,0x2cac2c0dcbcb2c77,0xcbdbcbdb77b7b7ac,0x1e077b7b7cb7b7b7,0x3e36e01c0e01c4e3,0xe39c69c61c9c9c1c,0x1c5e32e01c0e01c1,0xfb0fb0fb6ac1cac6,0x2cfb0fb0fb0dfb9c,0xb1e0ccfbccfb1cfb,0x2c1c5e01c001c0ef,0x1c001c9c69c61c2c,0xe15e22c1c2c1c1e0,0xc1e1ac2cac2c5e24,0x1e21e11e2ac2cac2,0xcb2dcb1e11edb1e1,0xcb2dcb2ccb0dcb8b,0xc2dcb2dcb8b2e18b,0x8bbd8b4e12cacac2,0x10f2e1ac2cac2cbd,0xbbd8b1e1ac2cac2c,0x1661ca6a163e1bd8,0xdf2c2c3fb3fb10f,0xc7b6716cb2cb21d5,0x1c0e160e162e1661,0xf3fb3fb1e61a1a1c,0x4cf22d90fcb23df6,0x1e617b1790f3dcb2,0x1c60e1c01c61161c,0xccc1e39e04e31e06,0xe35e01e31e6ccaca,0xb0fb0fbacccaccc5,0xcfb0fb0fb0dfb0df,0xfb1e06fb6fb2cfb2,0xd60d2c2c8b9e00e,0xb1e02c62c65e00d6,0xbcb0dae0cbcb00ec,0xddb0d9c0d4d9c0dc,0x9ccb9c6e0cbcb060,0x69cdb9ccbdbcb6cb,0xf22f1e07e2008fe2,0xb7e01edbfbfc7f83,0x1ed]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w55,w1,w2,w20,w379,w113],[w183,w55,w1,w2,w20,w113],[w55,w380,w2,w20,w56,w113],[w381,w55,w2,w20,w56,w113],[w55,w1,w143,w20,w56,w113],[w382,w55,w1,w20,w56,w113],[w55,w1,w2,w20,w383,w113],[w384,w55,w1,w2,w20,w113],[w55,w1,w2,w20,w56,w235,w113],[w55,w1,w2,w20,w56,w140,w113],[w55,w385,w2,w20,w56,w113],[w55,w386,w2,w20,w56,w113],[w55,w387,w1,w2,w20,w56,w113],[w55,w1,w193,w20,w56,w113],[w55,w1,w388,w20,w56,w113],[w55,w1,w2,w20,w389,w56,w113],[w390,w1,w2,w20,w56,w113],[w344,w391,w1,w2,w20,w56,w113],[w391,w1,w2,w20,w56,w113],[w214,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w215,w56,w113],[w344,w161,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w216,w56,w113],[w161,w0,w1,w2,w217,w20,w56],[w392,w0,w1,w2,w20,w56,w113],[w161,w111,w1,w2,w10,w20,w56,w113],[w111,w1,w2,w10,w20,w56,w113],[w214,w161,w0,w1,w2,w20,w56,w113],[w393,w1,w2,w20,w346,w56,w113],[w393,w1,w2,w20,w56,w113],[w0,w1,w29,w20,w346,w56,w113],[w232,w0,w1,w20,w346,w56,w113],[w161,w0,w1,w2,w20,w346,w56,w113],[w0,w1,w2,w20,w218,w56,w113],[w219,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w220,w56,w113],[w161,w0,w1,w2,w221,w20,w56],[w19,w0,w1,w276,w20,w56,w113],[w232,w161,w19,w0,w1,w20,w56],[w0,w1,w2,w20,w394,w56,w113],[w219,w161,w0,w1,w2,w20,w56,w113],[w161,w19,w111,w1,w2,w20,w56,w113],[w19,w111,w1,w2,w20,w56,w113],[w395,w0,w2,w20,w56,w113],[w0,w2,w20,w396,w56,w113],[w0,w1,w2,w20,w56,w397,w113],[w0,w2,w20,w398,w56,w113],[w270,w1,w2,w20,w39,w56,w113],[w33,w0,w1,w167,w20,w56,w113],[w33,w0,w1,w20,w56,w113,w165],[w224,w33,w0,w1,w20,w56,w113],[w161,w33,w0,w1,w20,w56,w113],[w399,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w400,w56,w113],[w141,w0,w1,w20,w39,w56,w113],[w401,w0,w1,w2,w20,w56,w113],[w269,w1,w2,w20,w39,w56,w113],[w0,w1,w143,w20,w39,w56,w113],[w0,w1,w2,w20,w349,w56,w165],[w0,w1,w2,w20,w402,w56,w113],[w111,w1,w2,w20,w39,w56,w113],[w161,w0,w1,w2,w20,w349,w56],[w145,w403,w1,w2,w20,w56,w113],[w403,w1,w2,w20,w173,w56,w113],[w0,w2,w20,w159,w56,w107,w113],[w222,w0,w1,w20,w159,w56,w113],[w145,w0,w1,w2,w20,w159,w56,w113],[w0,w1,w2,w20,w159,w56,w165],[w161,w0,w1,w2,w20,w159,w56],[w0,w1,w2,w20,w404,w159,w56,w113],[w0,w1,w2,w20,w159,w173,w56,w113],[w40,w0,w93,w20,w56,w113],[w40,w145,w0,w2,w20,w107,w113],[w40,w0,w2,w167,w20,w56,w107,w113],[w40,w0,w2,w20,w56,w107,w113,w165],[w224,w40,w0,w2,w20,w56,w107,w113],[w40,w161,w0,w2,w20,w56,w107,w113],[w40,w0,w2,w20,w173,w107,w113],[w351,w40,w0,w2,w20,w56],[w40,w405,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 2569 [0xc2cac2c1e04e15e0,0xac2cac2c1e11e0a,0xe11e01e11e61e11e,0xccc1ccc1c01c01c1,0x61c01c01c9c1c9c1,0xc8b1e00e1c5e061c,0xe0cc6cc61e0cc9c9,0xe7b5e71e09c69c61,0xdfb0dfb77b7b2e70,0x72cfb2cfb6fb6fb0,0xcdb0ddb0ddb77b7b,0x2c2c677b7b70d2c2,0xfe377b7b777b7b76,0x77b7b2e70e31e702,0x77b7b7dbacac2edb,0xb777b7b7ccacaccc,0xf1e69e27b7e277b7,0x7b7b70cfdbf93ff4,0x7b777b7b71e69e27,0xdcb0dcb7cb7cb77b,0xccb9ccbdbcbdbcb0,0x7b1e7db77b77bcb9,0x60d60d77b7b2e70e,0x9c77b7b79c0d4d9c,0x77b7b777b7b79c66,0xdb77b7b2e70e7b6e,0xcc1ccc6cc6db9c9c,0xdb9cdb77b7b71ccc,0x77b7b71c9c9c1c9c,0xb7b777b7b71c661c,0x7b70e15e702fe177,0xcac2cac2cac2c77b,0x7b71edb77b7b7ac2,0xc0e71c777b7b777b,0xfb3fb3d65f771c71,0xfcb2cb2db2dbdb3,0xa0e71c0c60c662d9,0x661c1c1aa10e7a7b,0x3fb3d27fd4f60e1c,0x1df290f3d9c9c3fb,0x1c62d90fcb2cb2a4,0xe617b1767660e1c6,0xe31e71e317b7b10,0xcdb02fe377b7b4e7,0x7b71c9c9c1c9cdb9,0x7b761cac6ac1c77b,0xe7b7e77b7b0e77b,0xdfb9cfb77b7b2e7,0x1cfb2cfbccfbccfb,0x1c9cdb9cdb77b7b7,0x2c1c77b7b71c2c2c,0x77b7b777b7b71c2c,0x2fb33fb770e171e1,0x1e1a70c110c2cbcb,0x71161db10f17aa7a,0x2dcbcbdb2cacac2c,0xc0dcbcb2c1edb4e1,0xc2c10f2e1ac2cac2,0xdb1cb2dcb2dac2ca,0xbd1e1cbdbcb2d1e1,0x24e15e21e1bddbdb,0xc2c1e1ac2cac2c5e,0xe11e21e11e2ac2ca,0xfbacac166e11edb1,0xbfcb2cb210f13fb3,0xb63e10e60e160e17,0xc0ea0c6ea611c7b7,0xb3cfb3cfb1e25ea0,0xe3c9e21e77dfb7df,0xcbcb21e30c335e71,0xf778c9c8cac8c332,0xacbcb8c1e38c33e0,0x2de35ea0c0ea0c6e,0xea8c0c5e71e3c9e,0xb2b92b2b90c0c8c,0xf8c45546c8c2b0b,0xd8c40f8c8c61f5ce,0xe0fe0fa0ca0cc2f6,0xf6d3b9e0f9e0f3b9,0xe0f2b0be0f0b2be0,0xfe0f0b4b0b4b0b2b,0xb4b0b0e8c45545c,0xc0f5c3dd5cf4b7b7,0xa6ca0ca0c6c0c94f,0xb6c3b93b96c96c6c,0xc0b2b0b2b6c2bdc9,0xb45546c6c8c8c0b6,0x3b5cc41df0b4b4b0,0x1b1b00e0b00b0b3b,0xc1b1bd2f5c775b5b,0xc06c6c04b4b70f5,0xc92b8c2b998c0caa,0xb4b2b0b8c0b2b2b8,0xf0b0b8c45544b0b0,0xb8c40f1e8c8b8be0,0x1df65c6d41df38b8,0xe25c2233a2a27c4,0xdddd05c2e41df5c,0xdb7b7bdb5cfc5ced,0xcd41df5cf6c7b70b,0xbab0c0ecb8bddab5,0x30fab3c23c2fbfba,0xcb2cbab2ddcbcbab,0xb9ccbcbab80f2dab,0xc6eaab7780fab2ca,0x3cfb1e25ea0c0ea0,0x21e7abfbabfb3cfb,0xb8bab8b5e71e3c9e,0xb5b2b2b6b6babab8,0x5b0b0bab80f2e0b5,0xb8b1eab8bab80f5b,0xab8b8b0b0b08f1ea,0xb5b5b2b2b6b6bab,0xdab80f5b5b8b8b0b,0xf0bab4b0bab0bcbd,0x4b5af8bad77b070d,0xce2f151df80f11f,0x80f3b980f80fa0ca,0xfa0f80f3b80f93b,0xb80f2b80f0b2bad8,0xb4b0b4b80f80f0b2,0xcabab45545af80f0,0x3b2b0c0cab0eaab0,0x2bab0e0bab2b2b3b,0xbfd80fab45546cab,0x30f0eabf2f251dfa,0xdfe0f6cab80fadab,0xa0ca0c6c0c49f351,0xc3b93b6c96c6ca6c,0xb6ce0fdc730df3b6,0xb0e6c0b2b0b2b6c2,0xb4b0b45546c6caba,0xbad99570df6cf0b4,0xb1b1b00e0b01b0b0,0x6f570df771bfdbbb,0xb4bfd4b9d9d1b1b8,0xb2b2b06c6c0ad1b1,0x8b8babab8b08f8ba,0x221b1b970df11fab,0xfb0f3b8b8b3b8b8b,0x5b5b8b8b5b2b2bb0,0x1b8b0e1b8b0e0b1b,0xad8b1b1b8bfd1bad,0xfd8b8b1e1b8bddad,0x8bab8b9d9d8b8b9d,0x3b2b1eaba0ca0c8b,0xb30fab3bab2b3bab,0xb2bab2bab0b2b8ba,0xb0b4bab80f30fab0,0xb80f45548b8b0b4,0x5af6cad7b70bab0b,0xadabad751df651df,0xf72ad36651df601f,0xdd025c0e2aa2dd6c,0xb7bdbedfcfced0dd,0xf7cf225c23322db7,0xb1e32db01f2dd2f0,0x6e31e61e81e91e6,0xe6b1e81e6b1e31e8,0xe366e31e81e01e81,0x6b1e85e6b1e31e81,0x91e81e61e81e3b1e,0xca0cebbb62c1e81e,0xebb49490ebbeba0,0xeb0b2b0b2bbbebeb,0xeb45bb5443b43bbb,0x1e366e35995ebbb5,0xe6b1e85e6b1e31e8,0x1e869b9b61e81e91,0xb3c333c3c3e81e3b,0x3cababa3ca3cafbf,0x2b6ab30fab0e08c0,0x3c2dabcb2bcb2bab,0x1b1bcdab7cab1d8c,0xb08f8bab0b8b8bab,0xb0e8b38b3ab0b8b0,0xd3b6b8b6b3b8b3b6,0xb0e88b5b6c6c00f6,0xb6c6c8bad8b5b5b8,0xb0bab0b6c0b1e6c8,0xc3dd6cadad8cf6ca,0xdc9b9cf6cdd36c36,0x3b6c3b6b3b6b6c6b,0x5b6c5b6cad0e6c8b,0xbab0b6c6c86c85b8,0xb3b3b6b36c8b30ba,0xb1e6c5b885b8b6c6,0xb6c8b6c6cdc9b8b8,0x51dfddad30babab0,0xc6b3b3b6b33adddb,0xbad8b8b5b885b6c6,0xf5cddddadadfdad8,0xcaa0c6c8b6c8b70,0xab0b2bab2b3b3b2b,0x45542b992b2b0b0b,0x8b8bab6c0b3b3b0b,0x6cab6c6cab7d0eab,0xbaba0ca0c0e6ab8b,0xab3b2bab6abab8ba,0x9bab7dab3bab2b3b,0xab0b2b0bab2bab7d,0x92b92b9bab7dab0b,0xb3b0b0b3b455469b,0xbab2bab2bab2baba,0xc0023c2024e008fa,0x8c06ab30fab0e08,0xab1b1b6ab7cab1d0,0xb93b03b9900caa0c,0xb2b0b0bdc0b2b2b8,0x93b3b945544b994,0x66dc6d008b8b1e,0xb7ba7ba3ca333c3c,0xb0e09b03c9b8b7bf,0x6c1b9b1b9b9b50f9,0x50f9b3c9cf9b6c1b,0xab9b4b4b9b9b4c9b,0x2ab27b27bab7b0e6,0x50f1eab8c68cabab,0xab2bab2b6b2b9bab,0xab7cab1d8c8c6b6b,0xb770e69bab4b4b9b,0x50f1e9b69b80f9b9,0x9b1b1b3b9b3b3b9b,0xb9beb0e9b64b4b9b,0x8ba0ca0c1e09bebe,0x9b3b093b03b9009b,0xb0b2b0b2b9b9b50f,0xb993b45540094b94,0x3cafbfb3c333c3c3,0xe05c03c8b8ba3ca,0xdd2dd2dd266acf5c,0xc5ced5c3cb51df5c,0x63b3b1e67b7b65cf,0xeb4b3b0c3b4b9b9b,0xc1e65cbcf771e6eb,0x9b4b9b4b1b1b70f5,0xb293391fb10ea1fb,0xd77ccbb0bbbb26b6,0xcbbbb3cbb13c13cc,0xa7a711cc1ebb0bbb,0xb26b21ebb39397bb,0x7bbcccc0cd0bbbc6,0x2cbba4f2cbb72ebb,0xb0e6b5bccf5b6b5b,0xafbb3b3b6b6b02fb,0x4dcbb418f7afbb66,0xb8af1e96bb6bbbb4,0xdf0b6b6bdc6b61eb,0x60fb4f261df6b280,0x1b6b380df6b260f2,0xc6b6bccf1b0e6bdc,0xfdcab1bdc1b6b6bd,0x6b6b1d7c7c1d361d,0xfbbec44c496dfbcd,0xc66771e6451d5b6a,0x69969dc7af1e6dcd,0x4b4b661bdc1bdc1b,0x94b6696692e6dc66,0x2f02f771e64b90c,0x1b81f1b41f18f1e6,0x6d64bdc4b1b361df,0xbbb51d5be0f6bbb9,0x541b5b8af96dbb4b,0xb6b6b0e36b334545,0x6b1e80e3b6b5b6b5,0x1e31e88b6e302f2e,0xc8c6b2e8bc8cbc8c,0x2f82e8b2e8bc8cb,0x5b5bbbbb494491e8,0x6bebeb6afbb8bb88,0x1e2cdcfeb8eb886b,0xe80888b8bc3c803f,0x88b40f6ba0f9b663,0x97afdc6561df3beb,0x8eb6b40f8becf33b,0x3b0eb86d3b761df6,0xfcf18f9d3b968bdc,0x5bbbbb68b63b8eb3,0xafbb8bb49449885b,0x8bc6b6b2c8c4f2c8,0xe8eb86eb9af8802f,0xc1e30ebb6bbbb663,0xe3bb3362e81e61eb,0x66e31e80e3b1ebb0,0xea31c66e81ebc1e8,0xeb25b5b2eb031c30,0x3cebcd772c4114eb,0xc3eeb0eb2c33c33c,0x2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w40,w0,w1,w2,w20,w176,w56,w113],[w40,w141,w0,w1,w20,w56,w113],[w40,w183,w0,w1,w2,w20,w113],[w40,w269,w1,w2,w20,w56,w113],[w40,w0,w1,w143,w20,w56,w113],[w40,w0,w1,w2,w20,w383,w113],[w40,w111,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w223,w113],[w40,w0,w1,w2,w20,w56,w140,w113],[w406,w0,w1,w2,w20,w56,w113],[w0,w106,w2,w167,w20,w107,w113],[w0,w106,w2,w20,w107,w113,w165],[w224,w0,w106,w2,w20,w107,w113],[w161,w0,w106,w2,w20,w107,w113],[w141,w0,w106,w1,w167,w20,w56,w113],[w141,w0,w106,w1,w20,w56,w113],[w161,w0,w106,w1,w2,w167,w20,w56],[w0,w106,w1,w2,w167,w20,w56,w165],[w269,w106,w1,w2,w20,w56,w113],[w0,w106,w1,w143,w20,w56,w113],[w224,w161,w0,w106,w1,w2,w20,w56],[w161,w111,w106,w1,w2,w20,w56,w113],[w111,w106,w1,w2,w20,w56,w113],[w0,w2,w20,w146,w56,w107,w113],[w145,w0,w172,w2,w20,w107,w113],[w0,w172,w2,w167,w20,w56,w107,w113],[w161,w0,w172,w2,w20,w56,w107,w113],[w0,w172,w2,w20,w173,w107,w113],[w0,w172,w2,w20,w173,w107],[w227,w0,w1,w2,w20,w56,w113],[w180,w0,w1,w29,w2,w20,w56,w113],[w0,w1,w29,w2,w20,w56,w131],[w270,w1,w2,w20,w56,w107,w113],[w0,w1,w2,w20,w228,w56,w113],[w37,w180,w0,w1,w2,w20,w56,w113],[w37,w0,w1,w2,w20,w56,w131],[w145,w0,w1,w93,w20,w113],[w94,w0,w1,w167,w20,w56,w113],[w94,w0,w1,w20,w56,w113,w165],[w224,w94,w0,w1,w20,w56,w113],[w161,w94,w0,w1,w20,w56,w113],[w0,w1,w2,w20,w271,w56,w107,w113],[w273,w0,w1,w2,w20,w56,w107,w113],[w229,w0,w1,w2,w20,w56,w113],[w180,w0,w1,w230,w2,w20,w56,w113],[w161,w0,w1,w230,w2,w20,w56,w107],[w0,w1,w230,w2,w20,w56,w131],[w0,w1,w2,w20,w275,w56,w107,w113],[w0,w1,w2,w276,w20,w56,w107,w113],[w0,w1,w2,w20,w56,w231,w113],[w232,w180,w0,w1,w2,w20,w56,w113],[w232,w161,w0,w1,w2,w20,w56,w107],[w232,w0,w1,w2,w20,w56,w131],[w0,w1,w2,w20,w176,w107,w113],[w145,w0,w1,w2,w167,w20,w107,w113],[w145,w0,w1,w2,w20,w107,w113,w165],[w224,w145,w0,w1,w2,w20,w107,w113],[w145,w161,w0,w1,w2,w20,w107,w113],[w351,w145,w0,w1,w2,w20],[w180,w278,w1,w2,w20,w56,w113],[w278,w1,w2,w20,w56,w113],[w407,w180,w0,w1,w2,w20,w56,w113],[w180,w0,w1,w408,w2,w20,w56,w113],[w122,w180,w0,w1,w2,w20,w56,w113],[w122,w0,w1,w2,w20,w56,w113],[w180,w0,w1,w2,w20,w56,w113,w281],[w283,w180,w0,w1,w2,w20,w56,w113],[w180,w0,w1,w2,w20,w233,w56,w113],[w0,w1,w2,w20,w233,w56,w113],[w180,w0,w1,w2,w167,w20,w56,w113],[w180,w0,w1,w2,w20,w56,w113,w165],[w224,w180,w0,w1,w2,w20,w56,w113],[w180,w161,w0,w1,w2,w20,w56,w113],[w182,w0,w2,w167,w20,w56,w107,w113],[w0,w1,w167,w20,w163,w56,w107,w113],[w141,w0,w1,w167,w20,w56,w107,w113],[w141,w0,w1,w20,w56,w107,w113],[w183,w0,w1,w2,w167,w20,w107,w113],[w142,w0,w1,w2,w167,w20,w56,w113],[w142,w0,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 2011 [0x93b4ecec99b51ccd,0xb8c8c2beb8c6bdcf,0xc8c08c2e00e23c02,0x8c8c61b1b8c1d8c7,0x8c68c40f008c2e0,0x3c03c1c4ebeb40,0xb1d5b5b1deb01c1c,0xb8b0e00eeb1e6ebe,0xa37b37b3a61eeb0e,0xc3c9b1b6c6c1b00a,0xc3c64b4b68d4c4cd,0xecf03c9b08b8b333,0xb7b8c0e28c7b66dc,0xb8c2b8c8c2b8c8c7,0x64b4b8c1d8c7c8ca,0x68c40f62e8c668c6,0x67b7bcc0e7cd7b8c,0xb4ebeb1b5b5b1beb,0xcccceb64b4b64ebe,0xa33c63eeb6ebd1f6,0x5c2dddd20033c30e,0x67b7b6edfcfced3c,0x3c5c08b8b333c3c,0xa0ca6f2c66f0ffcf,0xb0b2bbbbb4949a0c,0x99554543b43b40b2,0xd4f493b444c1ccd5,0xceb6b8c3b99af3c3,0x2b9bb0e4eb90caa0,0x455443b3b42b0b0b,0xbebbb62cbbeb9559,0xbeb0ebbeb0ebbebb,0x4f5bf5bf15bf1bbe,0xf4800f84a0f00fe,0xfec00fa0f00f84a,0xf8c5bb0f5b8c00fa,0xb9becec5bb61dfaa,0xfecc61df0e5ecec9,0x9b9b28f5cb5fd61d,0xf9b13fc0fececb5f,0xaf9bc0f19b19b1c0,0xe9bdcdc50fdcdcb,0xdc9b9b89b84849b4,0xb8c5b171df9b8c9b,0x9b5c0e9b28f5b9b5,0x9b59b59b5271df2e,0xe89b419b840df19b,0xf9b8c5b5b8c449b0,0xf840df0e9b559b5b,0xe9bdcdc50fdcdc23,0x5c471df10e9b38f4,0x8449d115c5c571df,0x9b8c5b5b8c48870f,0x5c5bfb5f5c555c9b,0xd70f9d70f5c5c12f,0xd5c5c70f9d5c70f9,0xc5c9b38f9bb5f9d9,0xc30f08c671df05b5,0x8c2bcaf1d40faaf8,0x22f871df20208c2b,0xb8c08c971df08c8c,0xdf1d8ce0f1b1b8ca,0x5f4cafe0f8c8cb61,0xaa71dfe0f28fcafb,0xc6c1b4c4c117ba7b,0xdc9b9b0dc50f01b6,0xb4cbaf4c9bdc4b4b,0xcf4fa80df27b27b9,0x50f8c2b8c8c2b8c8,0xcdc4b4b8cab8c68c,0x71df8c8c171df1d8,0x1df6ed138fb80dfa,0xc71dfaed471df6b7,0x2ed01f2c1ffc11a,0x7bed5c5c0edd71df,0x571dffc5ce71df7b,0xcbb9b9b8bf2c5cfc,0xb0e6b5b6b5b5b9b2,0x71dfbb996b6bbcfb,0xb4bb440e9b0ebb6f,0x9b993b3bbbbb6bb9,0x94494ebeb69b1ebb,0x81dfeb8eb886b6b,0x71df5b5b2c833f2c,0x8869f8bc0e8bbbbf,0x6ba0f9b93b661e86,0x8f181df3beb81b5d,0xb8eb3b93381df4b4,0xc4b481df1b9d9b63,0x5b2c9b9b2c7805f2,0xe8bb49449bb9b5b,0xb9bbc881b81b6b6b,0x9b9b48f86eb4cbc9,0xb4b84b2e8eb481df,0x3f2e2c1ebc1ebb84,0x2e85ebb72e81eeb4,0xb81b81eeb1ebc8bb,0x8eb2e8681eeb2e81,0x2bab2b442b0caa0c,0x5540b550b2b55ab5,0xdff80dfab4b4b5d4,0xb7cababbcabab801,0x80df0b2bbccb2bca,0xff80dfab1f80df1f,0xbc2eab3bbb3bbbc6,0xab5dab9babeb55eb,0xf11bcab7c0eabbc,0xd8c40f0eaba60fa6,0xb0eab5d0eab8c4d1,0xc2dabcb2bcb2bab2,0xc8c581df0ab030f7,0x1b681df5dab7c5d8,0x90dfabbcab1b1bab,0x2bbcaba0ca0c59f1,0xab2bbcababbc42b4,0xb50b5abbc5ab52b5,0x4b4b5d4554d1f7c0,0x1df0b552b7cd1fab,0xb0bcb2eb5bb3b158,0xdf190dfab1190df2,0xe3babbb11abab681,0xbebbc0eabbbbbab0,0xab9babebebab0e5a,0xab15f190dfabbc5d,0x80e15b11abbcbc0e,0xb0e50e5b6b5b5b1e,0xe18b6e11e869f2e5,0x69f888b2e85b1e81,0xdbc1dbc1dbc1d1e8,0x781dfab0b1e8bbc1,0xc1ab0b11f0b881df,0xb6d3b6b25fecec1e,0x5b6c6c3b6b42f6b3,0xc58f5b5bb0f0e5ec,0xc6c58f6c6ca81df5,0xf6cab0bab0b6c0b6,0x1c0f6c53fc0fb81d,0xc81df6cc0f16c16c,0x3b6c3b6b3b6b6c6b,0xc5b6c5c0e6ca81df,0xb6c6c56c55b55b6,0xb6b16c31f10babab,0xc5b555bec6c6b3b3,0x1df6c6ca1f31f6c6,0x1df10babab0b6cd8,0xb115c5cf81df5ce8,0xb555b6c6c6b3b3b6,0xc63f5cfdfdec58f5,0x16cd81df6c58f5c5,0x6c2babdc93b091df,0xb1b191df6c558b45,0xdc5b291df5504593,0xcaa0c1b391df6c2b,0x55ab52bab2b442b0,0xbab455406cab02b,0x490dfab6c0b55ab5,0xb6cabab6cbcab79f,0xdf6cd1f7cabab6ca,0x6c6c2b7b26c6c491,0x490df4b68f2b0b2b,0xb9d668f5beb5bb3b,0x490df1fd1b491df1,0xbd6f490dfabbcab1,0xeab3bbbabbbab3bb,0xbeb391dfab191df0,0xe50babebebab55a,0xbab9b0bbcabbc0b,0x9d93b691df168f5d,0xdf791df55645fd2b,0xabb0f93bb0f4b891,0x1df5504511f2b42f,0x690df4ba91df5b99,0x42bababa0ca0c89f,0x5ab2b7cababbc42b,0xab09b0eab5ab52b,0x5454b91df9b791df,0x1df2b50bab0b55ab,0xb2b7b2791df2bc9,0xdf4b690df4bd91df,0x81f9d9d6d91dfb91,0xbbb1ab690df1fd1b,0xab891df0eabbb3b3,0xf9babeb55eba91df,0xbabbcababe6f690d,0x1df9b9b0b0bab7ca,0xb5b5bccebf6fccd9,0x1df4498d9eb9dcfe,0xb5be91df0e5beb08,0xfeb6555b5b69feb5,0xb446eb6ebeb78fda,0xf5bbb84ca0f60ee,0x4dafdc61a1df58b3,0xb30f8b8bb2a1df15,0xc50bb8ec53a1df65,0xb1eaf78f9d5468bd,0xeeb6ebeb68b658b,0x12e6bcbc662e81e1,0xe51eeb1e80e1eb1,0x6bc6865e866e11e8,0xf790df21e30c11bc,0xf775a1df3e12790d,0xc7ea11332e16a1d,0xe31e15e35ea0c1ea,0x1e71e11e21e11e21,0xcbb3b17a1df0b1e1,0x90df2bbc60f2eb5b,0xf80dfbc2b0b60f21,0xc5a1df9b18a1df4b,0x1df0c5cfaf9a1df5,0xb94490c0c5c0eaba,0xf45549b9b2b0b0b2,0x68f5c5c71f5cecfa,0xdf7b7c5f52fd91df,0xa1df5c31fec4b9a1,0x55cfa1dfbcbb3b1e,0xfc0f0b1df4b7b7eb,0xb1dffaf4bec6a1d,0xeb51b1dfbcbb3bec,0x6d3b9a0ca0c73fec,0x1df0b2b3b92b1df9,0xb0b2b4b1df2b0b3b,0x55ec488f0bf54b54,0xb7b75cfaf447b1df,0xdfbcbb3bec4b52f9,0x5c0bf4b7b7eb58b1,0xbbb9b1df1c0f54b5,0x7b7ec5ebbcab1df3,0xb754b55c31f4bc5f,0x3b5c1bb1df88f4b7,0xfbb42f8b40f6ba0f,0xb1df98fbbbb0cb1d,0x5bbcabb0f6b7d6e,0x1df11f8bfb1df0bc,0xfab1c1df1b5b1b0c,0xdf0ab030f7caaf40,0xeab1b4c1dfa8f2c1,0xfabab2bab2bab2b1,0x202083f6c1df5c1d,0x8cb61df1d8c40fab,0xab030f7cab5d0eab,0xd8c8ca8f5d8b1df0,0xab1b7c1df5dab7c5,0xb1dfeb5a0fab1b1b,0xebeb0b0f8b30f5bc,0xf0511f1b0662fb8f,0xdfc61df98f6d4b52,0xc8fb8fec2c1dffb1,0x946d49998f0caa0c,0xcc1df0b2b2bbc1df,0x4b8f4b554b2b0b0b,0xec55cdc1df45ec54,0xec1df6d35fecec55,0xd61dfec6d561df6d,0x1dfec6d181dfecec,0x8f0d1df1a1dfecfc,0xec1d1dfc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w161,w0,w1,w2,w167,w20,w56,w107],[w0,w1,w2,w167,w20,w56,w107,w165],[w0,w1,w2,w167,w20,w173,w107,w113],[w0,w1,w2,w167,w20,w56,w131,w113],[w0,w1,w2,w167,w20,w56,w131],[w269,w1,w2,w20,w56,w107,w113],[w0,w1,w143,w20,w56,w107,w113],[w0,w1,w2,w20,w56,w131,w165],[w0,w1,w2,w20,w56,w144,w113],[w0,w1,w2,w20,w56,w234,w113],[w224,w161,w0,w1,w2,w20,w56,w107],[w224,w0,w1,w2,w20,w56,w131],[w161,w111,w1,w2,w20,w56,w107,w113],[w111,w1,w2,w20,w56,w107,w113],[w285,w161,w0,w2,w20,w56,w107,w113],[w286,w161,w0,w1,w2,w20,w107,w113],[w122,w161,w0,w1,w2,w20,w56,w113],[w161,w0,w1,w2,w20,w173,w107,w113],[w161,w0,w1,w2,w20,w56,w131,w113],[w161,w0,w1,w2,w20,w56,w131],[w0,w1,w2,w20,w107,w140,w113],[w0,w1,w2,w242,w20,w56,w131,w113],[w0,w1,w2,w20,w56,w237,w113],[w122,w0,w1,w2,w20,w56,w131,w113],[w0,w1,w240,w2,w20,w56,w131],[w241,w0,w1,w2,w20,w56,w131],[w0,w1,w2,w242,w20,w56,w131],[w0,w1,w2,w20,w56,w131,w237],[w243,w0,w1,w2,w20,w56,w131],[w122,w0,w1,w2,w20,w56,w131],[w409,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w245,w56,w113],[w0,w1,w2,w20,w245,w56,w113,w165],[w224,w0,w1,w2,w20,w245,w56,w113],[w161,w0,w1,w2,w20,w245,w56,w113],[w0,w1,w2,w20,w246,w56,w113],[w0,w1,w2,w20,w56,w248,w113],[w0,w1,w2,w167,w20,w56,w295,w113],[w161,w0,w1,w2,w20,w56,w295,w113],[w0,w1,w2,w167,w20,w410,w56,w113],[w84,w141,w0,w1,w167,w20,w56,w113],[w84,w141,w0,w1,w20,w56,w113],[w84,w183,w0,w1,w2,w167,w20,w113],[w84,w161,w0,w1,w2,w167,w20,w56],[w84,w0,w1,w2,w167,w20,w56,w165],[w84,w269,w1,w2,w20,w56,w113],[w84,w0,w1,w143,w20,w56,w113],[w224,w84,w161,w0,w1,w2,w20,w56],[w296,w161,w0,w1,w2,w20,w56,w113],[w84,w161,w111,w1,w2,w20,w56,w113],[w84,w111,w1,w2,w20,w56,w113],[w411,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w250,w56,w113],[w0,w1,w2,w20,w250,w56,w113,w165],[w224,w0,w1,w2,w20,w250,w56,w113],[w161,w0,w1,w2,w20,w250,w56,w113],[w0,w1,w2,w20,w251,w56,w113],[w0,w1,w2,w20,w253,w56,w113],[w0,w1,w302,w2,w167,w20,w56,w113],[w161,w0,w1,w302,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w412,w56,w113],[w182,w108,w0,w2,w167,w20,w56,w113],[w141,w108,w0,w1,w167,w20,w56,w113],[w141,w108,w0,w1,w20,w56,w113],[w161,w108,w0,w1,w2,w167,w20,w56],[w108,w0,w1,w2,w167,w20,w56,w165],[w108,w269,w1,w2,w20,w56,w113],[w108,w0,w1,w143,w20,w56,w113],[w224,w161,w108,w0,w1,w2,w20,w56],[w303,w161,w0,w1,w2,w20,w56,w113],[w161,w108,w111,w1,w2,w20,w56,w113],[w108,w111,w1,w2,w20,w56,w113],[w413,w1,w2,w20,w146,w56,w113],[w413,w1,w2,w20,w56,w113],[w0,w1,w254,w20,w146,w56,w113],[w145,w0,w1,w2,w20,w146,w56,w113],[w0,w1,w2,w167,w146,w56,w113],[w161,w0,w1,w2,w146,w56,w113],[w0,w1,w2,w20,w414,w56,w113],[w405,w172,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 1753 [0x58f1ba8fb5f652f4,0xa81df1b5d28fc8f0,0x4b3d1df1bf0d1df0,0x51b5d5b48fa0fbb8,0xcbb3b4b4c1d1df54,0x9b5c5c550eb55db,0xbbb45fecec1ec19b,0xab3bbbeb1dfbb6d3,0x4c1dfabbc0c1dfbc,0x5eceb9b9bbc7c1df,0xf0e5ececebeb62f5,0x1152f9b9b2bf5c52,0xbecf9b5d9b7ba7ba,0x1bdc4c3e9bbaf4c9,0x81df9b6c1b6c1b9b,0xb1df09b02a1df4cc,0x9b4b5d1df2e9b4c9,0x7b93f6d1df9b4b4b,0xf1d8c40f0eab27b2,0xeab9b0eab8c171d,0xdfabab2bab2bab2b,0x1dfabab630f7c7d1,0xdf9bab9b9b8c8cab,0xc0fab4b4bab4b8d1,0xbc0f19b19b17732f,0xbb3bbb9bbb5d1df9,0xdf9bab1b1b3b9b3b,0xc00bc9bbcab9b8d1,0x59b5eb5eb9beb9b5,0xa0ca0c99fc0f9b9b,0x761df9b5d9bc0f9b,0x9b99b9b271df4c9b,0x9b2bdc4c0e9b4949,0x9b5d0b9b0b2b0b2b,0x1df5c59b53a1df4c,0x51e9b54549b49b3d,0xc07f31f54b9b4b5,0xb2b0b2b4949a0ca,0xb54549d1df9b5050,0xf4b1bf54b9b4b559,0x1b38f96f6c5f9d1d,0x3bbb19b31f1d81df,0xec9bab9bbcabbb3b,0x17f31f9b9beb55eb,0x1df5cad1df1c5f9b,0x1df65c6cd1dffcbd,0xf7dd1dfe81dfdb47,0xffcfd1df115ced1d,0xf5c7cf5ca5ca0e1d,0xf1e5c571dffc5cfc,0x5c21e1dffc5c381d,0xfcf81df5c01f25c2,0xcc1fbb1df05c0eaf,0xf3e1df5cfc2e1df5,0xb3b5c77b5c7b4e1d,0x1dffbad1df18f9d9,0x4c9d5602f6bbbb5e,0xb5e1df1cbd1df78f,0x8f9b7b75669f6ebe,0x2e1df52f5ccd1df8,0xb481df9d65548bb1,0x555c13e1df4b4c1,0xf5cdd1df19b09bec,0x3b3bbb115c5c4e1d,0xeb9b9babbcbcabbb,0xf5cec00e505ceb55,0xcc9b09b01b1b7755,0xb5b5b4c4ccceb27f,0xb4ceb994c9449afe,0x4c5b5b890dfeb5be,0xb4c4c440eeb61e5b,0xb3b5564c2eeb64ce,0xf09b5c5ceb55dbcb,0xba0ca0c9b0c47fc0,0x3b93b99b9c0f9ba9,0x9b0b2b0b2b9b2b9b,0xe9b2bf9b5c9b5d0b,0x4b559b9b54549b40,0x9bec016e1df54b9b,0xfabbcab1490df19b,0xb3bab3bbb75f490d,0x7e1df0eab3bbbabb,0xab0e5abeb8e1dfab,0x9babbcabbcabebeb,0x90df19e1df5dabab,0xeabbb3b3bbb1ab6,0x55ebbe1dfabae1df,0xab85f690df9babeb,0x9b0eab7cababbcab,0xfecec1ec1ce1df9b,0xe1dfbb3b6d3bbb95,0xbcee1dfbcab3bbbd,0x9bbc0f1dffe1dfab,0xeb1f1df0e5eceb9b,0x9b9b3f1df5c3bfeb,0xb1c0f9bc9fc0f3bf,0xb4f1df9bc0f19b19,0xd3b9b3bbb3bbb9bb,0xab9b5f1df9bab9b5,0xc0e9b3f1dfbc9bbc,0x59b5eb5eb9beb9b5,0xb3bbb19b31f19b9b,0xbec9bab9bbcabbb3,0xb67f31f9b9beb55e,0x7f1df19b6f1df9b9,0xbbb115c5c8f1df5c,0xb9babbcbcabbb3b3,0x9f5cec3bfeb55eb9,0xfce1df9e1df5c5cd,0xc6ea9b6f1df9b3b,0xbebfb1e25ea0c0ea,0x21e11e21e71e1ebf,0x9877b1e11e71e11e,0x77b77feb54c30f6b,0x1df6b30f899f1df1,0xfec5ebeb54b54baf,0xeb4b51bf1df77b87,0xe9fcc4bcf1df77b5,0xf93beb3b9a0ca0c,0xbd1f0b2bebeb3ba,0x4b54b0b2bdf1df2b,0x55ec4cf1dfaf1df5,0xc0ccbfcc1eeb44eb,0xc9ebeba4ca0ca0c4,0x2b4c2b3beb3b93b4,0x4cebeb0b4c0b2b0b,0x4b4b54c5454eb44c,0xeb55ebeb55d6b985,0xceb55eb1ef1df04c,0xc530fd1f0a0feb04,0x30f5b08c30f00ebe,0x8c2bff1df30f7c8c,0x30f08c8c02202b8c,0xc5d1b1b8cab8c08c,0x8c30fc7f990df8c8,0xff1df5d5d8c1d1e,0x5ba90dfeb5ebeceb,0x2df5dff1df430f,0x6c6c1bdc4ca7b7ba,0xc9b9b04c9f1df01b,0x50fdcdc114c4b4b4,0x227b0e4c9b9b4cdc,0x8c2b8c8c2b8c8c7b,0x4b4b8cab8c68c30f,0xf8c8cdbfb90df4c,0x2df4c8c1d1e8c5,0xdfcf1df4c7b7596f,0xf1102df66fccc102,0x302dfaafc202dff0,0x1df02fc01f2b1ffc,0xf7b7bfc5c5c0fcbf,0xdf11402dff0fef1d,0x5cfcf0facff0fe41,0xc6ea502dff0ffc5c,0xb9e2de35ea0c0ea0,0xb3b77b1ebb1e71eb,0x77bf9f489b40f5bb,0xf5b40f3bbb602df3,0x6d84bb44b44b702d,0xb4b43802df77bd7f,0xc0af2c4bd8f77b4b,0x3b9bb96d3b9a0ca0,0xdf2b0bbc0b2b1ebb,0x2df44b44b0b2ba02,0xb4b0f0e5bb4d8f70,0xca0c9b0c1af2cbbb,0x9b3b93b9bb9a9ba0,0xb2b0b2b9b2bbbbb,0xbb540e9bbbbb0b9b,0x4bbbb3b44b4b4455,0x2df4880f5b09b4bb,0xbb6d09bbb44bb3b0,0x3b0b0fbb440fbc0,0xd0fbb40f6bbb6dbb,0xf40fab0ab40f05b,0xab2bab2bc02df1d4,0xab40f0abab02200e,0xdf80f1b1bab8c8c0,0xf1d8cab8cfbfd02,0x80f1dc02df80f1d4,0xbae02df80fc02df4,0x1b6c6c1b9b9ba7b7,0xb9bdc9b09b602df0,0xcdc4c0e9b119b4b4,0x7b227b9b9b8d50fd,0xfab2babab2babab,0x9b4b4bab8c8c6ab4,0x1d8cab8c0cfc90df,0x2df9b9b1d50fabab,0xd8f9b7b74d90dfe0,0x6f02df65c2cf02df,0x12dfaa5c012dfed1,0x2df025c01f25c5c1,0x7b7b5cb1f5c05c80,0x5c212dfed11b02df,0x412dfed312dffc0e,0xfb69bcd512dfeded,0x9bfb6fb9b80f0c0e,0x50f9b9b3c73c79b7,0xd9b0d29b29b29b9b,0x2c9b50f9b9bfbfb4,0xea0c6ea9b779b9b,0x3cfb3cfb1e25ea0c,0x3c9e21e79bfb9bfb,0xcf612df6b9b5e71e,0x9b260f260f9b60f1,0xb6b1b9b0e6b9b6b2,0xb9b6b9b9b6b1b6b1,0xb1d9b9b6b6b0b0e6,0xbcdab1b1b9b9b7c9,0xbb3c1e7f545499bf,0x9b69b545b1df71df,0xe9b9699b99b80f9b,0xb69b9b669b9b50f0,0x69b9664b4b9b0e69,0xb69b9b60c94b4b99,0x9b50f1e9b80f60e9,0xb4b9b4b9b9b80f1e,0xebbba0ca0c62cbbe,0xbbb4bb94eb49ebbb,0x5950b2b0b2bbbebb,0xb3b443b4554ebbb9,0x73377a7a7bbbbebb,0x11402ccd025b5b27,0xe70eeb2ceb2c7eb4,0x7ebeb0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w1,w255,w2,w20,w56,w113],[w0,w172,w1,w2,w20,w176,w56,w113],[w183,w0,w172,w1,w2,w20,w113],[w0,w172,w1,w2,w167,w20,w173,w56],[w111,w172,w1,w2,w20,w56,w113],[w161,w0,w172,w1,w2,w20,w173,w56],[w415,w1,w2,w20,w56,w113],[w416,w1,w2,w20,w56,w113],[w417,w0,w1,w2,w20,w56,w113],[w0,w1,w189,w167,w20,w56,w113],[w161,w0,w1,w189,w20,w56,w113],[w418,w1,w2,w20,w360,w56,w113],[w418,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w360,w56,w113],[w161,w0,w1,w2,w360,w56,w113],[w300,w111,w1,w2,w20,w56,w113],[w419,w0,w1,w20,w56,w113],[w0,w1,w29,w20,w369,w56,w113],[w0,w1,w20,w420,w56,w113],[w270,w1,w2,w20,w56,w307,w113],[w421,w1,w2,w20,w56,w113],[w367,w422,w1,w2,w20,w56,w113],[w422,w1,w2,w20,w56,w113],[w256,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w257,w56,w113],[w367,w161,w0,w1,w2,w20,w56,w113],[w423,w0,w1,w2,w20,w56,w113],[w161,w111,w1,w2,w20,w56,w87,w113],[w111,w1,w2,w20,w56,w87,w113],[w256,w161,w0,w1,w2,w20,w56,w113],[w161,w0,w1,w2,w20,w56,w258],[w0,w1,w2,w20,w56,w259,w113],[w424,w1,w2,w20,w369,w56,w113],[w424,w1,w2,w20,w56,w113],[w232,w0,w1,w20,w369,w56,w113],[w161,w0,w1,w2,w20,w369,w56,w113],[w0,w1,w2,w20,w260,w56,w113],[w261,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w262,w56,w113],[w161,w0,w1,w2,w263,w20,w56],[w63,w0,w1,w276,w20,w56,w113],[w232,w161,w63,w0,w1,w20,w56],[w0,w1,w2,w20,w425,w56,w113],[w261,w161,w0,w1,w2,w20,w56,w113],[w161,w63,w111,w1,w2,w20,w56,w113],[w63,w111,w1,w2,w20,w56,w113],[w174,w1,w2,w20,w56,w113],[w426,w0,w1,w2,w20,w56,w113],[w297,w161,w0,w1,w230,w2,w20,w56],[w304,w161,w0,w1,w230,w2,w20,w56],[w427,w1,w2,w20,w56,w113],[w175,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w428,w113],[w429,w0,w1,w2,w20,w113],[w0,w1,w2,w20,w430,w113],[w192,w0,w1,w167,w20,w56,w113],[w192,w0,w1,w20,w56,w113,w165],[w224,w192,w0,w1,w20,w56,w113],[w161,w192,w0,w1,w20,w56,w113],[w141,w0,w1,w20,w56,w307,w113],[w431,w0,w1,w2,w20,w56,w113],[w269,w1,w2,w20,w56,w307,w113],[w0,w1,w143,w20,w56,w307,w113],[w0,w1,w2,w20,w56,w377,w165],[w0,w1,w2,w20,w56,w432,w113],[w111,w1,w2,w20,w56,w307,w113],[w161,w0,w1,w2,w20,w56,w377],[w0,w1,w2,w20,w433,w113],[w0,w434,w1,w2,w20,w176,w56,w113],[w264,w0,w1,w20,w176,w56,w113],[w0,w1,w2,w20,w176,w56,w165],[w161,w0,w1,w2,w20,w176,w56],[w182,w145,w0,w2,w20,w56,w113],[w141,w145,w0,w1,w20,w56,w113],[w145,w269,w1,w2,w20,w56,w113],[w145,w0,w380,w2,w20,w56,w113],[w145,w0,w1,w143,w20,w56,w113],[w145,w111,w1,w2,w20,w56,w113],[w182,w0,w2,w20,w378,w56,w113],[w141,w0,w1,w20,w378,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 2392 [0xb49492af2ca0ca0c,0xb455495592b0b0b2,0xec3b449bbbb3b443,0x4eb1b6b081df93b4,0xb3c1c3c1c2eeb4eb,0xd5b5b1deb66cccce,0xb6ebd1febeb06601,0x48fbbec866eb60ee,0xb3377a7a7eb81bbc,0xced06602dbdb27b7,0xdf66dbdb75cedfcf,0x2df5c7b7b7f0f381,0x88bb882c712df771,0xea0c6ea481df5ceb,0x1e3c9e2de35ea0c0,0xc6ea77b7b777b7b7,0x3cfb1e25ea0c0ea0,0xb7b72cfb2cfb3cfb,0x777b7b71e3c9e277,0xb94490caa0c77b7b,0xe5bb495592b0b0b2,0xbbb62c43b3b44eb0,0xbebbbebeb1ebbebe,0xbadaddb3db3eb1eb,0xbad6b3bad3b6b1b1,0xbad0bab00f6d3b6,0xb1b1b0b812dfadab,0x1bad5b5bad0e8ad5,0xdb912dfdbad3ad1e,0xbab6b3b3b6b33ad,0xad5b885b1b1bab0b,0x5c1b1bad1badad1b,0xe360e1bad1bfd70f,0xdc3e361e363dc0c2,0xcccdcd33dc2dc263,0xc6eacd77cdccacac,0xc9e2de35ea0c0ea0,0xbdcdccd0e65e71e3,0x1e6dc6d663b63b63,0x3b0e64b4b1e69b9b,0x2e60c3b4b4b3b63b,0x66dc5c66dcdc66cd,0x7b7aa74b64bdc6dc,0xdbdb912dfdb5c27b,0x5ced5cfc5c066022,0x2df5c66dbdb330e7,0xbcb22cb7b77b5c50,0xb1e1b1e5b1e2b1e6,0xb1e5b02cb20cb1e6,0xb1e1b1e5b1e6b1e1,0xb7c8b1e5b1e1b1e5,0xe0b5b0e6b7c7c8b8,0x2b5b5b0b0b7c5d51,0xcb26cb1e6b7c5d2b,0x1e1b1e5b2cb2cb62,0x1e2b1e1b1e5b5e6b,0xe0b1e5b62e1b1e5b,0xa1c1c0e3c111e5b3,0xcab8c40f7ca3ca3c,0xbcb2b7c2b7c7cab8,0xd3c1d03c02d7ccb2,0xea7c1b1bcd67c001,0x3c1e25ea0c0ea0c6,0x9e21e71cbcbc1c1e,0xd0c115e71c3c3c1c,0x3e12cbcb22c1dac1,0xdcbcb1d0e18d771d,0xea0c0ea0c6ea0e11,0xe21e71e11e3c1e25,0x1e11e71e11e21e11,0x3b90c0c1d0ea1d0c,0x5546c6c2b442b93b,0xe1d30fa5ffc8d1d4,0xb9a0ca0c241dfec0,0xb8d0b2b8dec3b93,0xb54b8d8d0b2b8d2b,0x8d558d4a12df8d54,0xf4b7b754b50e1d44,0x90caa0cfc1dda12d,0xb41d42b2b1d93b3b,0x451d5441d4b554b2,0xe1d30f8b8b8d551d,0xf6fc6b12df18b8b2,0x2dffca2a2117c12d,0xfc0e25cfc5cf0f31,0xb7bdb22dd0dd0fc2,0xdfa12df6c7b75db7,0x6b6bfcc12dffcb12,0xc00e50551b1b0b0b,0xb1b1b70ffc772cff,0xaf260df6c06c04b4,0x4ca6ca0ca0c6c0c3,0x6c2b6c6c3b93b9dc,0x6c1d0b6c0b2b0b2b,0x4b4b56c54546c40e,0xc0d0c0ecb8bdd7c5,0xcbcb7c40f7ccc7c7,0x7c2d7ccb2cb7c2dd,0xc21c1ccbcb7c5d7c,0xa0c6ea7c775d23c3,0x1c1e3c1e25ea0c0e,0x3c1c9e21e71c7c7c,0xc8b1e7c8b5e71c3c,0x8b8b0b0bd12df1e7,0x5b0b0b5b0e6b7c7c,0xdd7c5d2b2b8b8b5b,0xa0df47c4b47c0bcb,0xf4be12df8bbd77bb,0xc541dff12df5d11,0xdb0f5d3b93b9a0ca,0xb2b5d2b5d0b2bbd5,0x2df5d44b44b1e5d0,0xc7c7c45d0e55d4e1,0xb3b90c0c7c0ea7c0,0xc6c2b7c0e57c2b93,0x2df7cfd5d7c45546,0x7cbd7c40f7cf7f02,0xf122df8d6c7c5d7c,0x9a6ca0ca0c6c0c3c,0xc2b6c8ddcdc3b93b,0xc7c2e6c0b2b0b2b6,0x44b4b44556c541e6,0xbdebebda0df222df,0x41b1b00e401b0b0b,0xf4afda0df771bfd4,0xbd1b1b4bfd4b9d81,0x42f11f06c6c01b1b,0xb7c7c8bd12df8b7c,0xb221b1b2b2b7c8b8,0x42f6b8b6b8b6b8b8,0xb8b558b2b2b970df,0xd1b8b0e1b8b0e0b1,0xdbd8b1b1b8bfd1bb,0x8b81ffd1b1b8bddb,0xb9d81f8b8b1b1b8b,0xf7ca0ca0c8b8b7c8,0xb7c40f7c3b93b940,0xe7c52b7c2b7c52b8,0x48b8b44b44b7c5d1,0x747c445d47c0e57c,0x422dfe12df6cbd7b,0xdf6edbd7cbd522df,0xdd222df72bd16422,0x2fcf0f5c5ced2aa2,0xdb7b7bdb220dddd0,0x2ed1e1df01f21122,0xa0c6ea2db22fc2dd,0xdc1e3c1e25ea0c0e,0x21e7730dfdc091df,0x90caa0c5e71e3c9e,0x2b556c52b6c93b3b,0xb550b45542b442b,0x6c7cbc7c8b8b7c6c,0xc1bfd1bfd6db8b3e,0x8d1bfd1bfd6db7dd,0x25ea0c1ea0c7eabc,0xb79c0d4d9c1e3c1e,0x7b7b71e3c9e277b7,0xc0ea0c6ea77b7b77,0x622df1e3c1e25ea0,0x7822df722df691df,0xb7b71e3c9e277b7b,0xa0c67c6677b7b777,0xb93b9bc7cbc7ca0c,0xc2b7c7c8b0e7cbc3,0xb7c64c7c57c52b57,0x7c457c5464c42b42,0xe81e150b0b54c7c5,0xe11e81e61e41e5b1,0x81e05e5b9e81e106,0x9e5bde85e166e11e,0xf8b7c0b1e41e61e5,0x8b8b7c0b8b0bd12d,0x6b88b86b0e8b18b1,0x5b6c6c00fec86b8b,0xbbd8b5b5b8b0e58b,0xb6c0b1e6c8b6c6c8,0xbd922df6c6c0b6c0,0xcdd16c16c1dd6cbd,0x6b6c6bdc4ca22df6,0xcbd0e6c8b86c86b8,0x6c56c55b55b6c5b6,0x16c8b10b6c6c0b6c,0x5b555b8b6c6b886b,0x6c6cdc4c8b8b1e6c,0xdbd10b7c7c0b6c8b,0x886b11bdddb22dfd,0x8b8b5b555b6c6c6b,0xddddbdbdfdbd8bbd,0xc7c6c8b6c8b70ffc,0xf7c7c2b7c2b7c2b7,0xf7c23c2024e0d12d,0x1d0e0ab8cab8c40,0xc7c1b1b667c1e01d,0xb2b8b93b3b90caa0,0xb444b2b0b0b8d0b2,0xc1e0455445054404,0x3c11661e08b8b8de,0xc7b1c7ba7ba3ca3c,0x4c8b9b4c9bdc50f4,0xdf4c6c1b6c1b4c1b,0xc004c3c4c03c0a22,0x7b67c664c4b4b0e4,0x50f7c27c27b27b7c,0x5b2b7c7cab8cab8c,0xc1d65b5b6c2b6c2b,0xb4b4c4c0e7c0e1d7,0xf0e4c7764c667c4,0xb4c5d4cbbbb4cbb5,0xc64b4b4c64c4c1b1,0xc1e04c4c54c551e4,0x3b93b950f4ca0ca0,0x4b000b2b0b2b4c8b,0xc4c50450540044b4,0xa1c1c0e3c1154454,0xf0f412dffca3ca3c,0xdd2dd28b8b5cfc5c,0xfc03c0b22dffcdd2,0xe67b7b0e600fc3c,0xc54b65564c4cbbbb,0xdf70ffc771e64b50,0xb4c4b661b1bfc890,0x85e166e11e8664c4,0x4c4c61e49e5b00fe,0xbeb4ec3b8d5b1e56,0x5b0b5b5beb8c6b9e,0xf260f4cfc22df8d,0xb8cab8c5bab0df26,0x7c1b8d1b5be91dfa,0x5bd22df8dbb0df5b,0x77665b5b8d5e5b8d,0x1b8d1b668ddaf1e6,0xe64b4b668d8d1b8d,0xc44b2e6446468d3,0x78f66776646644b4,0xd1bd22df1b9d1b9d,0x9bb92e64b8d4b9d9,0xbfb003c03cfb0ebb,0xbb0bbbb8c6b6b8cf,0xebb0bbbc0bb001e6,0x23c00e1d2b1d2b61,0x1d8cabab8c0e00e,0xd30f1e061b1b1d0e,0xb17b1a1d61e01d01,0x6c1bdc9b9bdcaa17,0x64b4b6003c4c1b6c,0xb8b8d2a1df3c3c11,0xe7cd7b663c04c08,0x6b1b9bbbb97b7b2c,0x4b4b6bb6bbbb1b6b,0xbbbcbbbb2cbb62c6,0xb1d0e21d7b61ebb6,0xc6c2b8cabab8c7b7,0x64b4b0e1d7c1d2b6,0xd61d62e1d30f1d1e,0xc5ced13c10ea13c1,0x3cfc2dddd2f0f5,0xdeaf3c3c1167b7b6,0x3663c0fc08b8be,0xe03b3b0ab7d7dab3,0xb0063b3b6eb88eb0,0x906b8c6b8c0fb0f,0x66dbbbb00f009b09,0xab2bab2b1eab699,0x30fab30f3e02024e,0xe01b01bab6ab6ab,0xab1b1b6ab7cab1d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w20,w378,w163,w56,w113],[w141,w0,w20,w378,w56,w113],[w183,w0,w2,w20,w378,w113],[w182,w141,w0,w1,w20,w56,w113],[w182,w183,w0,w1,w2,w20,w56,w113],[w182,w183,w0,w1,w2,w20,w113],[w182,w0,w2,w167,w20,w56,w313,w113],[w182,w0,w2,w167,w20,w435,w56,w113],[w182,w141,w0,w20,w56,w113],[w182,w0,w2,w20,w379,w113],[w182,w183,w0,w2,w20,w56,w113],[w182,w183,w0,w2,w20,w113],[w182,w0,w2,w20,w173,w56,w113],[w0,w1,w20,w163,w379,w113],[w141,w0,w1,w20,w56,w379,w113],[w141,w0,w1,w20,w379,w113],[w141,w183,w0,w1,w20,w56,w113],[w141,w183,w0,w1,w20,w113],[w141,w161,w0,w1,w20,w56],[w183,w0,w1,w2,w20,w379,w113],[w183,w0,w1,w312,w2,w167,w20,w113],[w183,w0,w436,w1,w2,w167,w20,w113],[w166,w0,w1,w2,w20,w56],[w0,w1,w2,w167,w56,w140,w113],[w0,w1,w193,w167,w20,w56,w113],[w0,w1,w2,w167,w389,w56,w113],[w285,w111,w1,w2,w20,w56,w113],[w297,w111,w1,w2,w20,w56,w113],[w437,w111,w1,w2,w20,w56,w113],[w286,w111,w1,w2,w20,w56,w113],[w304,w111,w1,w2,w20,w56,w113],[w287,w111,w1,w2,w20,w56,w113],[w299,w111,w1,w2,w20,w56,w113],[w288,w111,w1,w2,w20,w56,w113],[w306,w111,w1,w2,w20,w56,w113],[w111,w1,w2,w20,w173,w56,w113],[w308,w111,w1,w2,w20,w56,w113],[w285,w286,w0,w1,w2,w20,w56,w113],[w161,w0,w1,w187,w20,w56,w113],[w161,w0,w1,w2,w56,w140,w113],[w161,w0,w1,w190,w20,w56,w113],[w161,w0,w1,w2,w389,w56,w113],[w161,w0,w1,w193,w20,w56,w113],[w438,w1,w2,w20,w56,w140,w113],[w438,w1,w2,w20,w56,w113],[w0,w1,w265,w20,w56,w140,w113],[w439,w1,w2,w20,w56,w113],[w440,w1,w2,w20,w56,w113],[w441,w1,w2,w20,w389,w56,w113],[w441,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 369) (nx := stop_x_6) (decHints stop_P 1388 [0xab5e006fe7d14fe0,0xe06ab6ab8bab8b2e,0xab6ab30fab30f0ef,0xb7e002feeb1e6ab6,0xeeb1e61eeb5e01ee,0x2b8c8c2b1eeb1e01,0x7c8c1b001b0e0220,0x1e8c61b1b8c1d8c,0xc68c40f8c40f8c7e,0x94ecec445ec40068,0xdfcb1dfd0f96d6d,0x1c4ecb8f4d0fa9,0xbeb01d5b5b1d001c,0xe22dfd0f6ebeb60e,0x1e8b3e0a90dfd0f,0x40f6ba0f8001e61e,0xbbb0f22dfbb42f8b,0xf6beb6032df98fb,0xe8cd0fbb6dbbbb04,0x8c40f8c40f8c5e01,0xc8b8c8b8c5e068c6,0xebb1e606fe068c68,0xebb5e01ebb7e002f,0x1ebb1e01ebb1ebc1,0xff22dfd0f6d998f9,0xb8cfb00fbd0fa90d,0xbb60e0bbbb08c6b6,0x1e63e01e8b3e06bb,0xd0fa90df132dfd0f,0x1e01e61e01e8b1e0,0x600fe01e61e01e8b,0x62c2ebb9bb93e01e,0x6b8c2cbb3cfb3cfb,0x6bb66060bbbc6b8c,0xbc08fe0bb62ebb0e,0xc2b1e7c9ebc9e09e,0x7c40f2024e07c2b7,0x1e0ab8cab8c40f7c,0xb67c67c62e01b01b,0x8b7c8b7c1e07c1b1,0x4fe067c62e7c1e0,0x7e01e640f7c7c40f,0x2e1d2b1d2b7c67c6,0x1b8cabab8c0220,0x1d3e061b1b1d001b,0x1d61d3e01d30f30f,0x8b1d8b1d1e01e1d6,0xf1d1e061d61d1e0,0x61d61d1e030f1d3,0x2fe1b3e01e600fe,0xe60e1b1e60e03c00,0xf1dfa8fcaf00fe01,0x8bb10011e0c02dff,0xe05507cbcbc7cbb8,0xf01c01c0065560,0x405b1d5b1debeceb,0xb8b0f6446004c040,0x8feb0b0f8be22dfe,0xbb30f5b6232dfebb,0x5ba90dfebebeceb0,0x1e1b3e67b777b30f,0x77b77b3e61e4b1b6,0xb77b077b707b1e1b,0xbfa71df1e01e1b77,0x5e1be02df002df1,0x50f4c664c4c64c1e,0xc64464c40e4c5d66,0xdb1db14b4b2e4c64,0x6bbd6b8bd86bbdbd,0x7c0bbd0b7c00fec8,0xd5b1e1b0b332dfbd,0x1e1bbd5b5bbd0e5b,0x8d668dec1e6cd6bd,0xb4b2e60e564c4c8d,0x1f01f266365c664,0xf0fedfcfced6f0f2,0xf666bf6bffbfb0e6,0x66fb65c66f0fad1d,0xc225c5c4bf01f5c2,0x30e65ced5cfc5c65,0x2df5c665c550df3,0xc5c01f60fdb8b662,0xdfcfced0edb6f0f5,0xdb6dbcbcb0edb8be,0x2f0f5c5ced16fc1e,0x1c6ed0e6ed2ed01f,0xbf7bfedbd1df661c,0xf5c5cfc1c6fc1e67,0xcfc532df01ffc2f0,0xc66116fc0e6fc22f,0xd50dfd50df012dff,0xc3c7b1e20ea5c1e6,0x77b7b7edfcfced03,0xdf3c3c22afba5caa,0x5c20ea5c77f0fed1,0x3c3c7b1e2632df2,0x5c77b7b7ed5cfc5c,0x2df5c3c3c22a30ea,0xf0f5c5cedafc7740,0xb7b7aa03c3c7b1e2,0xdfd1dfafc0ea1c77,0x5cfcafc773c3c22e,0xe2732df2fc2f0f5c,0x77b7b7aa03c3c7b1,0x22212dffc0eafca1,0xed77a7a711773c3c,0xdfed2e1df5cf0f5c,0x60600edb2db27712,0xfc7b7b77fc7b7b0e,0xfc2f0f5c5cfc7aa7,0x66022dbdb832dfdb,0xdffc77117fc7b7b0,0x7b77bfc66dbdb512,0xfbcd4fc1ccd455c4,0x4bfadad35e1df95c,0xab6b3b3b6b33adad,0x5b885b6c6cab0b0b,0xfd70f5cadbcf3ead,0x64c4666cad6cadad,0xc64c4c60c44b4b44,0xd0e4c5d50f4c60e4,0xbdbd14b4c4b3e4c5,0xb886b11bdbd532df,0x55b6c6c7c0b0b7c6,0xbdfd70ffc3ebd5b5,0xb5666cbd6cbdbdfd,0xe6cd1e65560c54b4,0xb64b8d0e61e8dfc1,0xddb832dfdbbd1664,0xc0b0b7c6b886b11b,0xd1bbd5b555b1b1b7,0x1b1b70ffcbd1bbdb,0xccd1c60e1bbd1bfd,0xc50f50f4c0c1c1c4,0x24c24c24c5dcc4c4,0xe1c4c1c690f4c9c,0xe4c3c73c74c74c4c,0xa0c0ea0c6ea4c771,0xc4c4c1c1e3c1e25e,0x71c3c3c1c9e21e71,0x5b4ca41df932df5e,0x24c260f260f4c60f,0x4c5bab8cab8c5b4c,0xe5b4c5b5b0b5b5b,0x4c5b4c4c3e5b4c4c,0xc0ea0c6ea7c1b1b,0x7b71e11e3c1e25ea,0x71e11e21e11e277b,0xea0c6ea1e177b7b,0xcc1c1e3c1e25ea0c,0xc1c9e277b7b71ccc,0x7b7b777b7b71c3c3,0xac2cac2c160c1e17,0x160e18d8d28d28d1,0xcd77cd3e16cdcd0e,0x25ea0c0ea0c6ea61,0x11e21e71e11e3c1e,0x1e11e71e11e21e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 530 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w442,w55,w1,w2,w20,w56,w113],[w55,w1,w443,w2,w20,w56,w113],[w444,w55,w1,w2,w20,w56,w113],[w55,w198,w1,w2,w20,w56,w113],[w203,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w445,w20,w56,w113],[w446,w55,w1,w2,w20,w56,w113],[w55,w205,w1,w2,w20,w56,w113],[w447,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w448,w113],[w449,w55,w1,w2,w20,w56,w113],[w55,w199,w1,w2,w20,w56,w113],[w208,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w113,w209],[w210,w55,w1,w2,w20,w56,w113],[w55,w212,w1,w2,w20,w56,w113],[w55,w7,w1,w2,w20,w56,w113],[w55,w1,w2,w10,w20,w56,w113],[w19,w55,w1,w2,w20,w56,w113],[w8,w55,w1,w2,w20,w56,w113],[w55,w38,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w39,w56,w113],[w40,w55,w1,w2,w20,w56,w113],[w41,w55,w1,w2,w20,w56,w113],[w55,w106,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w107,w113],[w84,w55,w1,w2,w20,w56,w113],[w108,w55,w1,w2,w20,w56,w113],[w55,w172,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w113,w450],[w357,w55,w1,w2,w20,w56,w113],[w300,w55,w1,w2,w20,w56,w113],[w55,w1,w29,w2,w20,w56,w113],[w55,w1,w2,w20,w22,w56,w113],[w37,w55,w1,w2,w20,w56,w113],[w24,w55,w1,w2,w20,w56,w113],[w55,w1,w86,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w87,w113],[w71,w55,w1,w2,w20,w56,w113],[w63,w55,w1,w2,w20,w56,w113],[w55,w1,w230,w2,w20,w56,w113],[w55,w1,w2,w20,w56,w113,w451],[w232,w55,w1,w2,w20,w56,w113],[w452,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w109,w20,w56,w113],[w55,w1,w2,w20,w56,w307,w113],[w110,w55,w1,w2,w20,w56,w113],[w145,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w167,w20,w56,w113],[w55,w1,w2,w20,w56,w113,w165],[w224,w55,w1,w2,w20,w56,w113],[w161,w55,w1,w2,w20,w56,w113],[w55,w1,w2,w20,w173,w56,w113],[w55,w1,w2,w20,w56,w113,w453],[w354,w55,w1,w2,w20,w56,w113],[w308,w55,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w454,w56,w113],[w455,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w341,w113],[w342,w0,w1,w2,w20,w113],[w0,w7,w2,w20,w39,w56,w113],[w0,w1,w2,w456,w20,w56,w113],[w344,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w217,w20,w56,w113],[w0,w1,w2,w10,w167,w20,w56,w113],[w161,w0,w1,w2,w10,w20,w56,w113],[w0,w1,w2,w20,w346,w56,w113],[w0,w1,w2,w457,w20,w56,w113],[w0,w1,w2,w221,w20,w56,w113],[w19,w0,w1,w29,w20,w56,w113],[w232,w19,w0,w1,w20,w56,w113],[w19,w0,w1,w2,w167,w20,w56,w113],[w161,w19,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w347,w113],[w348,w0,w1,w2,w20,w113],[w458,w0,w1,w2,w20,w56,w113],[w0,w38,w2,w20,w39,w56,w113],[w300,w0,w38,w2,w20,w56,w113],[w145,w0,w38,w1,w2,w20,w56,w113],[w0,w38,w1,w2,w20,w173,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 530) (nx := stop_x_7) (decHints stop_P 6073 [0xaa20ea20ea51f2ea,0x2f3d1eae1f11ea33,0x37ea3aa70ea70ea7,0xb30fb03fb32325ea,0xe09e27373773fb3f,0x351f0e3aa3aa5e71,0xa7accaaca0e32a2a,0x10f5e302e3230ea7,0x2d1e391f20e372e3,0xc351f0e30c0e382f,0xe3e8f0e313133d30,0x2cc2ac2028b23370,0xcc6770cc0ac0db27,0x20ea20ea32eaac77,0xd0ea10ead30df0aa,0x3ea33ea70ea70ea3,0x21e373e305e35ea3,0xa33aa0e35e71e09e,0x92fa2ca0e32a2a3a,0xdfb2d0d220ea7a7a,0xc051ffb330c3222,0xfb3d2c1fb12c3dfb,0xb322f5f20f1e720f,0x3f3fb03fb30fb23f,0xd230e73fb320ffba,0xc00d2720d22c2020,0x2c7706f6770f8f02,0xaa2aa20f0ea33ea,0xea3d0ea10ea040df,0xea03ea23ea70ea70,0xc3f4d1e02b3f1e25,0x3f5e20221e790f4d,0xa2a2a5e71e072e2d,0xa2a2a2acb4e2aa2a,0xc00d8b0322d235e2,0xeadb770d9c0d4d9,0x8b20c1e273e202e2,0xe23d21210e20c0e2,0x7709c08b0db0e270,0xae3f34eadb779cdb,0xdf0aa2aa26f20f1e,0xf3d1eaf3f11ea340,0x9f71eaf1f71ea04,0x2d1e25eacbaa27ea,0x21e79c0d4d9c1e02,0xe71e072e22d5e202,0xe2aa22aa2a2a0e25,0x231e2a2a2a2a60f0,0xe28b20c20ea20f23,0x70e23d21210e20c0,0x4d08b8b01e2db0e2,0xe2db77db90f4d14f,0x8b08b00e273e202,0x6f34eadb77dbdb77,0xea20eaa2f20f1ea3,0xea70ea3daa11aa20,0x1e25ea1aa17ea70,0x112e21e71c111c1e,0x713e701c1011c2e2,0xa0e12a2a2caaca71,0xc27a7a13d0e1aa1a,0x10f2e102cac022ca,0xb2ac772c32e110f1,0x2e146f122e121028,0x2e101db27224f12d,0xea67703d10c0e10c,0x1170e119f1171e10,0xea20ea10f0ea33ea,0xea1aa540df0aa20,0x1ea13ea17ea70ea7,0x11e21e71e11e01e2,0xe1711e702e11e21e,0xa0e12a2a92facca4,0xcc3d1c7a7a1aa11a,0xc2d9c2220fcc31c3,0xc03d1c110c1223d1,0x29f3d1e73d1c0ea0,0x11c056fcc029c9c2,0x2cc7744f3d1c134f,0x9c2721c21122029c,0x711c67701c01101c,0x20f1ea54f34ea10e,0x6f21ea66f21ea39f,0x64f11ea640df0aa7,0xa07ea7aa74f3d1ea,0xf84f1e01e21ea73e,0xe09e21e7c2f61fb2,0x2a2a7a7a1e702e71,0x2e7aa7aa7a7a0e7b,0xd2f94f06602dbdb2,0x20f777b7b7f2fe2f,0x86f73777b37b49f7,0x27b22db2db202db2,0xdb72277ba4f72272,0xe77b7b076060b4f7,0xb7b7670c7b77b0c0,0x777b17b03f73d777,0xa20f0ea36eac4f71,0xad40df0aa20ea20e,0x7b7ea7aa3d0ea10e,0xd4fa6f1e01e277ea,0x9e277b7b713fe4f,0x77b7b7077b77b71e,0xa7a6772a2a7a7a1e,0x373720f77aa77aa7,0xe70c722db0e72277,0xea7717173d70c760,0x2f23f06602dbdb20,0x202db21e7f4f22f1,0x76060722722db2db,0x3230e2a0e2a25e70,0xe20e32d7e20e35e2,0x201df11e200e28b0,0xe270e2b6f3d2212,0xfb8b3fb330e233db,0xfb3dbfb3fb3fb38b,0xb224d2e28b2e2db3,0x2edb8b2c2c8b0e2d,0xe3a31e21e32cdb2c,0x29c2ac20e38bf3a0,0xe310fce3233db2db,0xcb2cb2cb2cb232d3,0xe333f0e303cb2cb2,0xe305f0e313133d0,0xbdb8b9cacac9c337,0x2da2ac9cac9c43fd,0xe30e2a22dcb801df,0x8b2dcbc6f2d0cb0,0xcb3d2c1cb12c3dcb,0x33259f2d7cb7db2d,0xc20e322d22b3f2fb,0x21e322db2db29c22,0xffb90f3fb3fb3fb,0xb2cb15f23fb3fb32,0xb22dcb2cb90f22dc,0xc2c2c9ccb25f22dc,0x9c2c9c53fdbdb8b9,0xe322e3a0e323a32c,0x3d31310e300e38b0,0x32e22e3db0e370e3,0xe38b1e323e35e20e,0xcacaccc9e21e3db3,0xc0afbacdbac2edbc,0x2e0fb303fb0c3a30,0x2fb51f0fb5e00e3,0x10e0fb0e3200fb8b,0xfb63f3d001fba1f,0xe3fb3fb607fb70,0xb36fb3fb3fb330fb,0xd60d2c2c8b1e063f,0x3032c62c65e00d60,0xf351f1e38b08b01e,0x38b36060cc0ac051,0xb0362e310f8e303e,0x32d2e379f32308b8,0xd668bccacacccd6f,0x6060cc0ac0351f34,0xe389f0e313133d3,0xfb1e3acccaccc337,0x20d2dfb2d0d2fb00,0xd2c1fb12c3dfb0e3,0x6f20f7fb7620ffb3,0x38b00d0fb0330fbe,0xbfb606056f02c00e,0xfb01e30fb8b3fb38,0xfb63fb320ffbf6f3,0xd2c2c8b08b0d036,0x6071f02c00d60d8b,0x30c3a32c62c73f60,0x3320e38b3e3a30c,0xe370e33d31310e3,0x7e35e00e32e02e36,0xcaccc1e01e362e30,0xcccaccc5e01e6cca,0x3dfbaac10facafba,0xe14d9c9c4dfb33fb,0xa6f94f84f1c111c0,0xfb10f9c2fb0e123f,0xdfb10fac0fb29c3d,0xfb7ac3dfb0e30ac3,0xb3fb3fb3fb10fac7,0xb3fb331183f1313f,0x1c111c9c4d9c4d3f,0x5f1c111c9c4d9c4d,0x11c11c32f93f45f3,0x14f4d4dc3fa3f2e3,0x99f1a0e1a134f5e1,0xf1e312fd4fd2fb2f,0x183f1313f6f2e390,0x4d17f1e307f3132e,0x65f1214d2e14d55f,0x7f4d37f27f12d2e1,0xbf2e10157f2e14d4,0x1e185f75fb9fa9f9,0x71e167fc9f3e195f,0x1a0e1abf1a0e1d9f,0xf0e120e12d0e13d1,0x87f0e173e100e177,0xd4d20ffb310f3fb,0xe4fe2f61f4e14d0d,0xb320ffb10f3fb22f,0x132e1320ffb10f3f,0xd4d10f3fb320ffb,0x10d4d0d4d1e10d4d,0xe1c7fcbfbbfe9f1e,0xe30e1a0e3dbf3a31,0x3631df0e320e32d0,0x9f0e370e33d3300e,0xe190f9c9c90f1e3f,0xfc2f3d1c110f11c0,0x130e17e3f4f13ff2,0x11c9c90f9c90f1e3,0x90f9c90f3d1c110f,0xd7f3d1c110f11c9c,0x1c13d1c1afebf0af,0xfba7fbf20fa710f1,0xdb70d7fb7337720f,0x2fb4e744f72c70e3,0xf0fb20d2dfb2d0d,0xc3dfb0620ffb0cf2,0xdbfb0e33d2c1fb12,0xfb63fb36fbdb3fb3,0x30e70e320ffb07f3,0xd2c2cdb0ddb0ddb3,0x61cf2c2c60d77db0,0x2ca5f772afe7f677,0x7b7b2e70e32e72e3,0x4e365e373a0e3a37,0xb7dbacac2edb4e37,0xcacccdb2e32377b7,0x762e30377b7b7cca,0x7310e3133d377b7b,0x20f77a777b77a7b3,0x6777b2777bdb727b,0x241df10e77b0777b,0x7370e32cf3d7717b,0xb77b7b2e70e33e73,0x3fb36fb63fb3fb3f,0xddb0ddb71e3773fb,0x677b7b70d2c2cdb0,0xb3af777b7b762c2c,0xe3541df3a3777b7,0x3cf21e3f7f2d4e3a,0x1310e300e34af0e3,0xdb71e37320f333d3,0x31e7cc7ac70e3db7,0x74e310f5e362e3db,0xbccacacdb6db4ddb,0x776ccacacccdb77d,0xa20c2a2e2ac77cc6,0x220f238e205e20c2,0x17f4d1e0215f1e23,0xe202e21edb90f4d,0x2db0e270e23d2121,0x5e0db2e24cf6e202,0x2022020d28b21edb,0x8b2060df0e8b0ecb,0x2cbcb2db2db29c2,0x2dcb3cb8b0d00d8b,0xddb0d9c0d4d9c30d,0x200cb0cb220224d0,0xe2cb626cb2cb2cb,0xb8b9c60db09c08b0,0x7cb8b8b3dcb19c1c,0x90f9cdb9c2dcb7db,0xf23230e2160df0e2,0x3d21210e28b2e220,0x260f9e2db0e270e2,0xf4d55f4d08b8b09e,0x2db3e203e21edb90,0x2edb0db08b08b00e,0xe0cba20ccb0c0a2,0xcf20f003cba41df3,0xf10e0cb0e28b0cb5,0xd41df3d001cbc41d,0x7cbe41df70e0cb,0xcb022022020208f6,0xbcb8b2020202020e,0xd9c0d4d9c1e022dc,0xb20220cb2260ddb0,0x6cb2cb622dcb2cb8,0xe2a2e269cdb9c5e0,0x36e212120e15e2a0,0x32151df220f25af2,0xccc8bcc8b290f1e2,0xb0e20e11edb1c111,0xe270e23d2200e28,0xb1e20e1218b2e2db,0xdb8b1c18b11c0e2d,0x2ac2db11c1db1c1e,0xdf1a0e1a5e11e22c,0xc2cbcb2db2db2251,0xf110f2e1ac2cac2,0xcb2ac2cac2c32e11,0xb2cb213d3e121cb2,0xb8b351df2e102e1c,0xe1551df5e16cfdbd,0x30e1a0e121a0e170,0xe18b0e121110f0e1,0xe15e2db0e173e100,0xc1e1ac2cac2c6e25,0x2122e11e2ac2cac2,0xe1db11edb8b2e11e,0xa23dcb651df3da21,0x120f0d3cb30d3dcb,0x3dcb751df3d0cb0e,0x7cb7db3dcb0e208b,0x2d3f20d2cc27cf3d,0x2db21c1120e122d2,0xcc0d22dcbcb4d2db,0xd3d1c14d11ccc0d,0xdcb2cb4cf2cc0ddb,0xcf22dcb2120e1222,0xfdbdb8b1c111ccb8,0xa0e2a2e211c11c9c,0x3220f23ae260f7e2,0x4d37f4d68b8b61e2,0xe28b3e2db77db90f,0x2db223d21210e200,0x8b68b61e273e262e,0xdb77db8bdb7db7db,0x720e7b7227227272,0x77a277ba2727b272,0x60d60d22dcbcbdb2,0xf777b7b79c0d4d9c,0x3777b37bb51df720,0xdb2cbdb26cb2acf7,0xb7cb227222dcb2cb,0x77b7b79c669c7dbc,0x77b7b76777b77b07,0x71777b17bccf73d7,0x230e2a2e2a1e26af,0xe200e263e220f23,0xe27b9e27223d2121,0xf4d47f4d1e6225fb,0xcf5e262277b7b790,0x677b77b71e673e28,0xdbcbdbdba277b7b7,0xdb0d3cb30d2dcba2,0xb2dcbdbdb0cb77cb,0xdb9c1cb19c3dcb0d,0xcb2722720d2db1e2,0xbcb272729c2db20e,0xc0d4d9c60d4d0d2c,0x6cb2cbdb2db770d9,0x9c7227cb22cb2cb2,0x779cdb77db9c690f,0xc1a10c0a1c5e0db,0xc8b2e01c1011c0e1,0xf07af03001ccc9c9,0x111c1e031c18f020,0x208b021ccc6cc61c,0xc69c61c111c2e01c,0x1c7001c3d01c0e19,0x61c2e01c0e101607,0xb08b02c0ac0611c1,0xd5f1d5f2e101e18,0x2cac0ac2cac2c606,0xc32e110f110f2e10,0x8b108b8b0ac2cac2,0xdf12d2e18af122e1,0xd3e10190f668b261,0x61df1164e1606013,0x10c10c1a0e170e13,0x8b0e110f0e130e1a,0x60e173e101120e1,0xac2cac2c2e05e15e,0xe0ac2cac2c1e11e0,0x11e0102e11e61e11,0xcc31c3cc3d1c5e16,0x9c3d1c2d9c21c20f,0x1c763d1c001c0e12,0x9c0f8f0cc0dcf3d7,0x601c01101c0e18b0,0x71fcc0cc9c9c8b60,0xc1cf3d1c157f11c0,0x118b1c08b9c0cc6c,0xe101c9c69c8b1c8b,0x7161c611c6060100,0xc0a70c0a70707070,0xdb07707707070e00,0x561df030e0db8b8b,0x35f1e030ecf020f0,0x206776d7fe9fa9f,0xe0fcf020761df08b,0x7db77db8bdb8bdb3,0xf3d00109af11e00e,0x6000e7071e0600aa,0xb7b3e70e7b5e7677,0xf06601edbe5f2e77,0x7b7b70afbbfb9f45,0x7b37bb61df720f77,0xb0dbdb0c61df7377,0xf720e77b7bdb71ed,0x5f7db727b77bd61d,0x7761e77b7076060b,0xb17b28f73d777b7b,0x7a7b777bbaf71777,0x37b3777ba70c7b0c,0x72777bdb727b20f7,0x77b3d717b1777b07,0x777b77b2e70e7b7e,0xcbf75f93f1e01edb,0x1edb1e077b7b7ebf,0x777b771e077b7b7,0x6660df0e677b7b77,0xd0e62db66363620f,0x6616163d60e72db2,0x660db7db767670e0,0xf43fdb7077076767,0x7f85f32f0660db53,0xfdb0db6067761afc,0xdb6778bdb9cfdb6c,0x76776700e7006060,0x70e1db79c706f7cc,0x773d1ca7171df3da,0xdb9c9cdb1e71c711,0xc3cc3d1ccc73fcc6,0x1c195f11c31c20fc,0xbcc3af772afe7f3d,0x9c2d9c21c9cdb9cd,0xb1cdb11db1c3d1c2,0x6271df3d01c9c77d,0x7761c61161c3d1c0,0x15e7110e72e10e76,0x1a0e1a177b7b775e,0xc2cac2cac2cac2c7,0xe110f177b7b71e1a,0x177b7b71e11edb32,0x77b7b762e1db2e12,0x7b175e171162e101,0x8f30e77ba777b77a,0x7b471df20f7737b3,0x7b6777b2777bdb72,0xe15e70e13d77077,0x9cdb77b7b0e71717,0x1c111ccc6cc6db9c,0xdb9cdb777b7ba5f7,0x1c77b7b71c111c9c,0xe10e77b7b761c161,0xe1a0e1571df1a171,0x1df2d1e110f0e130,0x71df0e1caf21e167,0x2c7ac73d2e100e18,0x1e71e171e1db7db7,0xac2cac2cac2cac2c,0xfdbac772c10f2e1,0xdb77db1e1db16db9,0x1e973e167761e161,0xb28bfb0e2b6b2b2b,0xfba20c7d0cfb8b2f,0xbb2fb971df7da20c,0xe90b4e91e2b1e1b2,0x7e2b6b4e2b7e90b0,0xbb7d3e2b1b3e2b6b,0xbb5bb47d1e1b7dbb,0x1b4b1b4b0e1b47d5,0xb90cfba2a20cfb3e,0x408e2b0b0b2e9090,0x1b4b0e1b405bb5bb,0xfb1e2b1e91b1b4b,0xb1e1b2bb2fb02fb2,0x8e2b1bae900e91e2,0x5e1b0bbbb01e2b6b,0x5201df2e11e2b1e9,0x50e98993e2b1e11e,0xe2b3e51e2b82e91e,0x2fe41e51e1b1e51,0xffb0e2b5b2b2b1e9,0xb1e1bb6f2fb2860d,0x2b2b5b2e2b5e91e2,0xe93991e1b0e2b5b,0x91e31e83e3b8b8e3,0x880e93b9902e93b9,0x1e6b8b6b0e97d3e9,0xb3b0b3b3b0b0e3b,0xe80e96b8b1e6b3e8,0x1e3bbcf2e3b1e8b1,0xa30c31e0b1e3b1e8,0xb1e31e802e3a30c3,0x3b2b3b93b1e0b3b0,0xe0b2b0bbe3b2b3b9,0x858584801fe0b2b0,0xe01e8604b04b0e04,0xdfaa71df30c31e81,0x3b93b0c0c33a3b71,0xe0b2b0b93b2b3b2b,0xc485858480e0b2b2,0xf4b8c4be0fc71df8,0x31e0b1e3bd71dfe0,0xb3e0b1e31e833f2e,0xb1e8be0b2e3b87e3,0x3b1e8e71df8be0f8,0xa30c3a30c31e0b1e,0x3e0b1e31e805f2e3,0x3b2b3b93b2b3b93b,0xb0e0b2b0b4e3b85e,0xcf71df6c08cde0b2,0x858584806cc71df8,0x81df2e1b1e80e0b4,0x8b232377b77b3e80,0xb3b90e1b6d1b1b8b,0x1b00f6d3b98b93b8,0x2b1b2b0b8b0b2b6d,0x8b8c0b8b0b008c0b,0x8b8b00b00b181df,0xb4b4b1b6decec00f,0x5b5b8b0e88b5b0e1,0x1df248f38b1e1b8b,0xb2b93b3b9335c238,0x71df8c481df2b0b0,0x68c60b0b5c0b0b6c,0x7b1b8b5b885b1b1b,0xb1bdd1b43f5c77b7,0x5c1b70f5c0e1b5c1,0x70f0e71df5c01b1b,0xb081df1b5c5cfc5c,0x90e1b8b1b4b4b1b4,0xdfcbf60df2e0b1e,0xf0ccbc6f8bcb8bf6,0xadd0ccbaab0cf60d,0xcb1e5b681df581df,0x92b4e93e0bddcbdd,0xdf0b4e95b1e92b0e,0xb781df2b4e0b781,0xe0b881df9e0b2b0e,0xb58f8b80f8b1e5b1,0xdf80f45b55b55b45,0xdfab4b80f4baba81,0xcb1e0b1e91e5bb81,0xcb00cba00ccba00c,0x1e0b0cb0cb1e5b00,0xb2b0bde92b0e92b9,0xb8e0b5b6e0b2b0e0,0x4b0e045b55b55b45,0x1e5b1e01e5b604b0,0xa6c0ccb1b2e0b1e9,0xdb470dfcbaab0ccb,0xb1e1b1e5b59fdbcb,0x5b5e92b0e92b93e0,0xb1b2b2e0b2b0b6e9,0xb0b0b1bae0b1b0e0,0xb81dfabc81df6c0a,0xb45b55b55b45b06c,0xd81df2e1b1e5b0e0,0x2b0b1e2b1e0b3e5b,0xb5b5e0b781df0b0b,0xdf2b2b1e6b1b2e0,0xcb2770dfcb0e2b77,0x2b2b1e1b1e5b15f2,0x1b3e5b1e6b0e2b3b,0x2b5b2e2b0b2b2b1e,0x1e1b1e5b0e2b1b2b,0xdf2b2b0b2b2b1e5b,0x1df5e2b3b2e2b870,0x2e0b2b2b5b2e2be8,0xe0b881df0b0b0e2b,0xfcb1e6b1b2e0b5b5,0xb1e5b25f2cb2870d,0xb1e1b3e5b1e6b1e1,0x1e5bf81df2e1b1e5,0xb1b6d1b1b7b777b,0x8b0b091df8bab0b0,0xc11f08b8b0e0ab0b,0x8b1b4b4b1bb0fece,0x1b6d1b8b8b23231b,0xf3b98b93b8b3b91b,0xb2b0b8b0b2ba0fb0,0x1b11f1b8b1b0b2b1,0xb5b5b8b0e88b5b1e,0xab60b0bfd8b1e1b8,0xb6b81dfab191df6,0xf2391df2291df30b,0xad2b93b3b933d70d,0x5b1b1b2b2b1b0e0b,0x1b7b777b1b8b5b88,0xcfd0fd58f01b5c1b,0xbfd0e4b1b1b9dfcf,0xfd70df1bfdd81df1,0x9d1b1b5c1bdd1b53,0xdf1e1bfd1bad1b9d,0xf6e11e90e1b8bf81,0x50e983e91e11e5a1,0xe6b3e51e6b82e91e,0x2fe41e560601e51,0xb0e70dffb1e5b1e9,0x9e93cfb3cfb63f0f,0xca3c0cfb60605e5b,0xb6b2b6b5e90cfba3,0x64b63b02b6b0b6b0,0x9465bb5bb463b04b,0xfb60fb06fb1e6b4e,0x3cfb3c3cfb3cbbbb,0xbbbb0be6b00fe93c,0x399bb6bb66006006,0xe31e83e3b06e30e9,0xdf3b993b996b2e91,0xb0e963e9880e9491,0xe91e6b1e83e3b1e6,0x1e3b62e3b1e01e80,0x3b68f93b91e3b1e8,0xe30e932e94e3b65e,0xb991b2e91e31e866,0x6b0e94b3e9880e93,0x81e61e81e6b1e81e,0xe833ebeb3c0eb31e,0x88c6b6beb93b3b90,0xbb1016eb6eb8eb8,0xb5bbb8bbeb8002c0,0xbb44bb0e584881d5,0xeb8bb0e8bb886bb6,0x62cbb171eb1e8eb8,0x5b1b8bbeb8eb33c3,0x1dfebbb449881b5b,0xb0e580e4bb9bb969,0x98bb8864b4bbb44b,0xeb88bbbb0e83b93b,0xbeb06eb8eb6b8c6b,0x8eb2e8eb8e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w51,w1,w2,w20,w56,w113],[w357,w0,w2,w20,w39,w56,w113],[w0,w1,w29,w2,w20,w39,w56,w113],[w37,w0,w1,w2,w20,w39,w56,w113],[w0,w1,w31,w20,w56,w113],[w33,w0,w1,w20,w56,w113],[w0,w1,w230,w2,w20,w39,w56,w113],[w232,w0,w1,w2,w20,w39,w56,w113],[w0,w1,w2,w167,w20,w39,w56,w113],[w0,w1,w2,w20,w39,w56,w113,w165],[w224,w0,w1,w2,w20,w39,w56,w113],[w161,w0,w1,w2,w20,w39,w56,w113],[w0,w1,w2,w20,w349,w56,w113],[w403,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w159,w56,w113],[w40,w41,w0,w2,w20,w56,w113],[w40,w0,w2,w20,w56,w107,w113],[w40,w0,w2,w20,w56,w113,w450],[w40,w0,w1,w2,w109,w20,w56,w113],[w40,w145,w0,w1,w2,w20,w56,w113],[w40,w0,w1,w2,w167,w20,w56,w113],[w40,w0,w1,w2,w20,w56,w113,w165],[w224,w40,w0,w1,w2,w20,w56,w113],[w40,w161,w0,w1,w2,w20,w56,w113],[w40,w0,w1,w2,w20,w173,w56,w113],[w354,w40,w0,w1,w2,w20,w56,w113],[w0,w1,w459,w2,w20,w56,w113],[w41,w0,w172,w2,w20,w56,w113],[w0,w106,w2,w20,w107,w113],[w0,w106,w1,w2,w167,w20,w56,w113],[w0,w106,w1,w2,w20,w56,w113,w165],[w224,w0,w106,w1,w2,w20,w56,w113],[w161,w0,w106,w1,w2,w20,w56,w113],[w0,w172,w2,w20,w56,w107,w113],[w0,w1,w29,w2,w20,w56,w107,w113],[w37,w0,w1,w2,w20,w56,w107,w113],[w0,w1,w93,w20,w56,w113],[w94,w0,w1,w20,w56,w113],[w0,w1,w230,w2,w20,w56,w107,w113],[w232,w0,w1,w2,w20,w56,w107,w113],[w145,w0,w1,w2,w20,w107,w113],[w0,w1,w2,w95,w20,w56,w113],[w180,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w56,w107,w113],[w0,w1,w2,w20,w56,w107,w113,w165],[w224,w0,w1,w2,w20,w56,w107,w113],[w161,w0,w1,w2,w20,w56,w107,w113],[w0,w1,w2,w20,w173,w107,w113],[w0,w1,w2,w20,w56,w131,w113],[w0,w1,w2,w20,w56,w131],[w351,w0,w1,w2,w20,w56],[w0,w1,w2,w20,w245,w56,w113],[w0,w1,w2,w460,w20,w56,w113],[w0,w1,w2,w20,w56,w295,w113],[w84,w0,w1,w2,w167,w20,w56,w113],[w84,w0,w1,w2,w20,w56,w113,w165],[w224,w84,w0,w1,w2,w20,w56,w113],[w84,w161,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w250,w56,w113],[w0,w461,w1,w2,w20,w56,w113],[w0,w1,w302,w2,w20,w56,w113],[w108,w0,w1,w2,w167,w20,w56,w113],[w108,w0,w1,w2,w20,w56,w113,w165],[w224,w108,w0,w1,w2,w20,w56,w113],[w161,w108,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w146,w56,w113],[w462,w0,w1,w2,w20,w56,w113],[w0,w172,w1,w2,w109,w20,w56,w113],[w145,w0,w172,w1,w2,w20,w56,w113],[w0,w172,w1,w2,w167,w20,w56,w113],[w161,w0,w172,w1,w2,w20,w56,w113],[w0,w172,w1,w2,w20,w173,w56,w113],[w0,w172,w1,w2,w20,w173,w56],[w354,w0,w172,w1,w2,w20,w56],[w0,w1,w2,w463,w20,w56,w113],[w464,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w465,w56,w113],[w0,w1,w2,w466,w20,w56,w113],[w0,w1,w2,w20,w355,w113],[w0,w1,w2,w20,w356,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 530) (nx := stop_x_7) (decHints stop_P 5585 [0xc3a30ca3a3a1e3b,0x27d2de3b3a3a8a8a,0x73c1e87d2721e83c,0xe96b5e93991e8cd7,0x880e9791df3b9902,0x1e83e3b66e33b3e9,0x6b1e83e3b1e6b1e3,0x3b69b9b61e80e91e,0x3036b03e81e3b62e,0xb923c2cb200cb0e0,0x8b6b6b3b03b93b96,0x6bab6bab06b02e6b,0x609b0eb88eb3e6b0,0xb0b2bab2b6b06b6b,0xe6bab6bab0b6b0b2,0xab1b1b65b7cab5b0,0x33ab3c891df3cab3,0xe6b0996b0e3bab9,0xb3b2b0b3b0b2b92b,0x9babeb88eb0b90b2,0xb8b3c6b6b3c80fab,0xb2ab2cb260fabcb8,0x6bab6bab06b02e6,0xb2b0b2bab2b0e6b,0xab5b6b6bab6b0b6b,0xe3bab1b1b80f5b7c,0xe31e879f2e31e2b1,0x1e89e2b9e3b1e2b1,0xe3b04fe0b1e81e1b,0xe3b1e31e8d6f2e31,0xdf991df1e82e3b85,0x1e8c91dfb91dfa91,0x8bab6b3c33c36bab,0x2ab27b260fab7b8b,0xe6b3b96b93bab3b9,0xb6bab6babab6bab2,0xb2bab2b0ab8b06ba,0xfabab2b3b2b3b3ba,0xab6b6beb88ebd91d,0x6b0b2b0b2bab2b6b,0x8b8b0e6bab6b6b0b,0xb4b4b80f5b7cab5b,0xbab3b996b33c3c3a,0xb2b0ab606bab93b3,0xb2b3b2b3b3bab2ba,0x6beb88ebe91dfaba,0xb27bab7b666bab6b,0xb2e6b8b6b6b2ab27,0xb6b6bab6babab6ba,0xb6b0b2b0b2bab2ba,0x5b69b2e6bab6bab0,0xab4b4b9b5b7cab,0x3c77b7007b0e0303,0xb9093b03b98b8b3c,0x6600f6d0e06d003,0xb1b6bdaf0ab6b06b,0x991df6d8b1b8b1b8,0xb00e80eb78f6d0e0,0xf009b06d060ebe,0x3c3c64b4b66decec,0xc79b77b77b9b7b66,0xdf9b3c33c39b33c3,0xb0e09b09b9b8b1a1,0xb93b99b99b9b50f9,0xc1b6c1b9b1b3b9b3,0x9bab9b8ba91df9b6,0x66b9b6bab6b2a1df,0x9b50f9b69b09b09b,0xb9b4b3a1df0e9b4c,0x93b4b3b99b99b4b4,0x8eb9beb3b9b3b94b,0xb99030030089b8eb,0xe0ab6b6b093b3b03,0x9b0eb88ebeaf9b0,0x8b73c77b77b07b1e,0x9b50f9b0e09b009b,0x9b6c1b6c1b9b1b9b,0x50f9b0e09b0b91df,0x639b4b4b9b9b4c9b,0x3b693363c5a1df3c,0xb9bab6b6bab9960e,0xb3b3b63b3b4b9969,0x63c3c00eb88eb994,0xc3ccdcd77b7667b6,0xf5c0e05c068b8b3,0xcfd1b5c1b5c1b667,0x9b05c668bc91df5,0xdf65c5cfc5c70f9b,0x32e3b64b4b64b6a1,0x8a30c3a30c389f7e,0xb62e3bbcf3b1e31e,0xb83e3b692e3b92e3,0x7d80f7d63b3b63e3,0xb7d2b9b0b9b2b80f,0x4b67d9b9b80f1e80,0xb61e89a0f4b9b99b,0x486a1df69b3a1df9,0x1e93e80e3b485858,0xb0cafba0c3a6ba6b,0x9e6bde9a7a7abbaf,0xd773c7a1dfbbbb3c,0x9cd99bb7bb8a1dfc,0xfb6f70dffb1e6b0e,0xd0cfbacd0cfbe6f6,0x6fb6fb2cbbbbfbac,0x5e961e962e96b2e9,0x2e6b1e963e99a1df,0xaf2b6b0b6b0b6b2b,0xdc4b65e6b0b6b2bf,0xdfbbbb63b6d4b63b,0x1dfc5f6652f66ba1,0xf0e94dc5bb5bb4ea,0x1df3b99bb6bbfa1d,0x33b3b66e93b9e949,0x3b83b3b0e96b5e3b,0xe31e806e30e3b62e,0x1e81e6b1e81e6b1,0x93b2e95b5e91e81e,0xdf2e93b9941e9449,0x2e3b1e8f6f6e39a1,0x6b3b6b2e81e6b2e3,0x81e6b2e3b0b1df3b,0xdf1e3b03b1b1df2e,0xbf4b1df3b1df2b1,0xf63e3b1e888f80e9,0x966e93b9e93b7b1d,0x1e31e866e368f3b9,0x1e6b1e81e6b32e3b,0x3b1e61e81e3b6b3b,0xe982e3b1e81e3b0,0xb8bb11bbbb3c0bb1,0xbb45542e81d5b5bb,0x2c00eb303bb86bb6,0xb9bb93b83b98bb00,0x6b8c6bebbb3e8bb3,0xeb0e86eb6eb8eb88,0x43b559553b4498eb,0x1bbbb7a1df3cbb14,0x84881d5b5bbb8bb1,0xa1dfbb6bb44bb0e5,0x3ebeb8b1df3ceb3b,0xb6beb99bb0e3b893,0x1dfeb6eb8eb888c6,0xbeb871f1e2cbb89b,0xb0e81b1df2e8bb8b,0x73c7beb1e8eb8ebb,0xb8b8b1b0e07b073c,0xeca0f06deaf0a0f1,0x3030064b4b6b0fec,0x9093b03b98b8b0e0,0x6a0f2b1df006d03b,0xbab1df08c6b06b06,0xb1dfeb00e80eb006,0xb60e7cd7b006060b,0xb9b1b6c6c1b007b7,0xc0e4b668d4c4cdc9,0xb93b4b3b96952f6d,0xc3c663c3c3b63b94,0xbcb1df63c33c3633,0xdc3b1df09b9b08b8,0x68b3b63b93b96966,0x6b66b8c6b98f68c,0xeb8eb1df6eb0e606,0x300378fdc0e0868,0xc6b6b093b3b03b99,0x73c7b60eb88eb008,0xb6c6c1b007b7b00e,0xb4b68d4c4cdc09b1,0xdf009b08b8b1e064,0x3b96960e066dc4b1,0xd7b3b63b94b93b4b,0xdfd1b0067b67cd7c,0x669dfcfc9d65c1bf,0xf3c63c5f641f0e4b,0x60e3b693363cfb1d,0x88eb668c6b6b8c99,0x8b3c3c663c3c00eb,0xb6641f0bf065c08b,0xb8a1df7bb1606068,0x1b5b5b1b8bb11bbb,0xb90c1dfebbb44988,0xb44bb0e580e4bb9b,0xf2cbb8fa1df4b4bb,0xbb8bbeb8eb33c373,0x83b9bb93b83b90e8,0xc6bebbbbb2e888f8,0xeb01c1dfeb8eb6b8,0xeb4948eb2e8eb8eb,0x399bb4bb42c1dfbb,0xb99bb0e3b893eb3c,0x8eb0eb6eb8c6b6be,0x8bb11bbbb77bb10e,0xbb4554881b5b5b1b,0xbb8bb62cbb864b4b,0xb0e8ebeb8bbbb5e8,0x6e3a30c3a30c31e3,0xb90e3b93b3e31e86,0xb7d0b9b2b602fe3,0x8904b64b9b902b9b,0x67d00e3b4858584,0x1e87d69b9b8b61e8,0xb33b3b3e86009b00,0x2e3b791df93b90e3,0x4b2e3b83b3b0e91b,0xe31e866e31e90e3b,0xe81e6b3b6e963e91,0xe869b9b61e81e6b1,0x1e11e583f6e11e43,0xb82e452e482e4844,0xa8f1e51e5b3e51e5,0x56c1df5c1df4c1df,0x97f197f177b77b3e,0xf00f1becec35f97f,0xa0f4800f84041b11,0x7f6d0a0f00f08084,0xf3b900f4b4ba0fb,0x8fec6d3b9a0f93b0,0x8c5bb0f5b8c6deca,0xf4dcdc5bb8f7c1df,0xb1f62f44b0f0e500,0x77b77b62fdcdcc8f,0x1950dfdc45f950df,0x1dfdc950df1dc1dc,0xf01b6c6c1b4c4cbc,0xc4b4bdc9b9b0dc50,0xc844b44b4b84dc4d,0x99b4c4c1df4c9b8d,0xdcdc3bdc3b93b9dc,0xc5b8c5bcc1dfdc8c,0x4dcb1f0edcc8f5bd,0xdf1dcdc5dc5454dc,0x4b88dc444b1dc740,0xb8c93b3b944dc4b8,0xdc455497fdc8c5b5,0x93f740df77b77bdc,0x50f01b6c6c1b4c4c,0xbdc4b4bdc9b9b0dc,0xdcdc9b4c5c1df4c9,0xb1fec1df1dcdc1df,0x49d11b1fb1ffc1df,0xb3b94468870f8864,0x54dcdc8c5b5b8c93,0x1f77b77b97f62f45,0xbc1ffcb1fb1f32fb,0xc09d70f01bfd70f1,0xfc5c70f4b4b9d5c5,0x62f9d9d5cfc6c1df,0xf6e31e9dcdc1dfdc,0x5b992e32e3b1e807,0x1e9442e90d1df2e9,0x2e81e6b3b993b994,0x6b2e3b1b3b1b3b6b,0xe3b63b1d1df2e81e,0xe93d1df9b9b1bf1,0xe3b2e85d1df2bf88,0xab1e80df13b4b4b3,0xb92cb2cb17fe80df,0xe5b6b3b96b93bab3,0xb0e5b6b0e5b6bab1,0xb0e5ab40e5babab6,0x52b55ab2bab2b445,0xab9bab6d1dfabab5,0x2b6b2e5bab5b5b5d,0xab0b5b0b2b0b2bab,0xb7d1df0ab05b7c5b,0x8d1df5dab7c5b6b5,0xdfab1ab1b1bab1b,0xab911abab9d1df09,0xb40e5bab996b0e3b,0xab2bab2b445b0e5a,0xbad1dfabab552b55,0x90dfab5b5dab9ba,0xbab5b5b2cb2cb55f,0xbab6b0e5b6b0e5b6,0xb2b0b2bab2b2e5ba,0xab05b7cab5b0b5b0,0xab7c5b6b5bbd1df0,0xb1b1bab1bcd1df5d,0x565f2e11e2b1e3ba,0x1df1e3b3e2b1e11e,0xb1e3b1b3b1e53b0b,0x1df2e52e2b2e51e2,0x9e0b1e51b51e1bdd,0x7f2e11e3b1e0b1e5,0x3b1e51e3b1e11e52,0xffd1dfed1df1e51e,0xdf11e51e1df0e1d,0x7f390dfab5bab139,0xb93bab3b927b27b3,0xe5b6bab5b5b3b96,0xab5babab6b0e5b6b,0x5ab43e1dfab2e1df,0x55ab2bab2b445b0e,0xb5b4e1dfabab552b,0xb0b2bab2b0e5bab5,0xc5bab5b5b0b5b0b2,0xf5d5e1dfabab65b7,0x5dab7c5b6b5b6e1d,0x1ab4b4bab4b7e1df,0xb0e3bab91ab590df,0xab8e1dfab5bab996,0xb445b0e5ab49e1df,0xbab552b55ab2bab2,0xf590df5b5bae1dfa,0xab1e5b6b27b27b47,0xab6b0e5b6b0e5b6b,0x2bab2b6b1e5bab5b,0xe5bab0b5b0b2b0b,0x9bbe1dfabab65b7c,0xbab9b5b6b5bce1df,0xab4b4bab4bde1df9,0x454452e45b449be4,0x57f6e11e8ee1df2e,0xdf2e85b1e82e12e5,0x1e81d1df80e481b1,0x2e5dd1df55b51e5b,0xdffe1df1e5051e5b,0xf63e53bf1f1df0f1,0xa10c2e11e3b53f1d,0xb1e11e505e1a10c1,0x3b093b43b43b92e3,0x63b1e53b3b02e3b4,0xb02b00b02b01e3b,0x41e5bc6bc61e51e0,0x5604b04b0e0404e5,0xdf10c11e5652e04e,0xc0c11a15f1dfa4f1,0x1df93b43b43b93b0,0xf1df0bbc0bbc2b6f,0x8f1df42e541e52b7,0xf1df4baf1df9f1df,0xe3bdf1dfcf1df4bb,0xe3b1e11e59bf9e11,0xfbc7d1df1e3b1e57,0xbc5e1df1e5bcbd1d,0xfef1df3e5bcbe1df,0xe5102df002dfff1d,0xba9fa7fa7f1a7f11,0xb6d3b9b0f6d77b77,0xb1df6d3b9202df93,0xcb7fececa8fec6d2,0xb302df5bab6d1bfe,0xc5b502df402dfab5,0x1f1bec1bec1b42fe,0x5ec49b9bed1dfec1,0x5ec0ec044602df0e,0x802dfec702df5505,0xec0fe1dfec5cd8f,0x8f9b9ba02dfef1df,0xdfececb02dfececd,0x4b4bec4bd02dfc02,0x9b77b77bb9fc0fec,0xf9bc0f19b19b1c0f,0xb3b1df9b5d9be02d,0x99b93e9b4c1df4c9,0xb1bdc4c3b9b3b93b,0xfd1df9b6c1b6c1b9,0xb5bf02df9bab9b5d,0xb00f1df4c5b9b5ba,0xe9ba02dfff1df09,0x4549b40e9b4c9b5c,0xb4b012df9b9b59b5,0xb5112df0e9b4b4b9,0x9b9b59b54b4b9b54,0xe3b9b919b940df1,0x7f9bab5b5bab999b,0xb9b4b449b0e59b4a,0x2df9b9b554b559b4,0x7b75f940df9b9b21,0xb4b1df9b5d9b77b7,0xdc4c3e9b5c1df4c9,0xdf9b6c1b6c1b9b1b,0xdf09b01f1df4c0e1,0x4c9b312df9b9b002,0xb4b9b4b412df2e9b,0x612df5c512df19b4,0xc3b99712df115c5c,0x9bab5b5bab93b3b5,0xf455fc544812df9b,0x5c5569f1df5c912d,0x5f5ca7fd8f65c655,0xf5c9d0e5c77b77b8,0xf1e5c6c1dffc5c0b,0xb5c1b81ffc5c3d1d,0xdf1e1df5cfd1b5c1,0x5c03bffcce1df6e1,0x312df9bd8f102df0,0x5cfca12df5cc1f9b,0x4b5c4bc12dfb12df,0x1e495f6e11e85c4b,0x8f2e85b1e82e12e5,0xdf2bf882e493e488,0xe45b441e5b2e85d1,0x441e5b2e51b55b50,0x2df1e5650e4d12df,0x44544a12df9b9bb0,0xf6e11e3b54b4b4e5,0x1a10c1a10c11e5c9,0xb43b93b1e55e3b5e,0xc5dbc5d5e3b43b93,0x2b9b0b9b2b5d1e5b,0xbbc9b7e1df5d0bbc,0x2df1e5bcbcde1df9,0x2df09bf12df9b0e1,0x2dfc02df9f1df02,0xf412df9b012df9bd,0x540e545c12dfb12d,0x11e567f6e11e3bae,0x1df1e3b1e55e3b1e,0xdf1e5bccd1dfbc8d,0xf1e5bc222dfbc122,0xdf522df422df322d,0x4b2e3b1e4b1e5622,0x9f6e11e3b4b2e56e,0x53b7b1df5e3b1e5d,0xe93f1df6e51e1b1e,0x1a10c10c177f6e11,0xe11e5722dfeba10c,0xe92e59940e948e91,0xb2b6b0b6b2b2e6b2,0x2df6e51e6b1e50b6,0x22dfa22df922df82,0xebc22dfeb42e545b,0x1e91e5ebeb4beb4b,0x2e1a10c1a10c2e1,0x94989942e91e11e5,0xb82e91e51e982e94,0xb0b6b2b6b0b6b2b6,0xe541e51e6b1e51e6,0x56eb4beb4b0eeb42,0x7f6e11e91e51e03e,0xe1a10c1a10c11e58,0xe940e94992e55e91,0xb6b2b6b1e51e6b5,0xb1e51e6b0b6b2b6b,0xfebeb0ebd22df0ee,0x545f22df4c4ce22d,0x7fec7b777b8e540e,0xfeb5051bec11f1b9,0xeb0eb5ec5eb032d,0xbeca7fec0ec822df,0xecec1ec1e22df4b4,0xb00f3b9a0f00fe9f,0xeca0f00f3b9a0f93,0x5b8c00fa0fec6dec,0x32df132df8c5b42f,0x2df0e5ec44c4c5b2,0xc532dfc1f4bf4433,0xdc4c7b777b4bf4c4,0x4c922df01b6c6c1b,0x4c54c4b4b4c9b9b0,0xb4ceb54b54b4beb5,0xf50df4cbbff50dfe,0xdf4cf50df14c14c1,0x9b4cdc50fdcdc632,0xc3b93b94c90e4c9b,0x732df4c8c4cdc3b4,0xc532df5b4c5b8c5b,0xc54544c44cc1f0e4,0xebeb4c554b4c4c54,0x4c31f1554c4beb4b,0x5b8c994c0e3b4c91,0x4c4c4554ec4c8c5b,0x6c6c1bdc4c7b777b,0xc9b9b04ca22df01b,0xcdccbf31f4c4b4b4,0x2e4c9b9b4cdc50fd,0xeb6eb5fc54c832df,0x777beb932dfeb565,0x1bfcfd1bb1ffc7b,0x4bfc5c5c0fcb22df,0xc1fa32df1f22df4b,0x41f11c1fc1fb32df,0x5b8c93b3b70f3b99,0xc4bf45544c4c8c5b,0x70fc1fc1fc7fc1fe,0xfc5c5cfc41f70f9d,0xc4bf81f81f70f41f,0xf6e31e3b4c832df4,0x30c3a30c30c3631d,0x3b1e31e4c32dfbba,0xb3e453b93b53b98e,0xb5b0b5b2b2e5b1e3,0xf6e41e5b1e40b5b2,0xdff32dfe32dfd32d,0xbbb142dfbb5e4042,0x30c31e4bbbb4bbb4,0xe406e31e3ba30c3a,0x93b53b53b93b1e31,0x2b5b0b5b0b5b2b5b,0xbbb4b0ebb4e483e4,0xb1e3b1e47e3b6bb4,0xe480e41e5b1e41e5,0x30c31e3b82e41e01,0x31e4f9f6e3a30c3a,0x3b53b93b53b93b1e,0xb5b2b5b3e3b3e45e,0x2df0ebb2b5b0b5b0,0xe41e5b8e400ebb24,0xb9b342df1e41e5b1,0xc7b777b3e4442df9,0x4041b6d11f1ba7fe,0xbb46d4bb542dfbb,0x97f6d06dd32df0bb,0x1b7f1342df4b4b6d,0x3b6d3b9d7fb7fb7f,0xc6dec6d3b9642df9,0x42dfab5bb0f5babe,0x9bb0f00f5b842df7,0xdf44b0f0e500f49b,0xa42dfb0f00f5c942,0xb00fb0f942df9b9b,0xb6c6c1b9b9b7b777,0x9bdc9b09be32df01,0x4b4bbb49b49b4b4b,0xafc0fbb9bbb44b4,0xbc0f19b19b1c0f9b,0x99b94c0e9bb42df9,0x80fdcdc3b9b3b93b,0xbab5bc42df9bab9b,0xba42df8d50f5b9b5,0x54549b40e9b5c0e9,0xbbb9b444b9b9b59b,0x40df1449b4bbb4bb,0x5b5bab93b3b919bc,0x49b0e59b4b7f9bab,0xb9b9b7b777b9b9b4,0x9bf32df01b6c6c1,0x40df9b4b4b9bdc9b,0xfdcdc4c0e9bebfc,0xe9bd42df9b9b8d5,0xbbe42dfbbbb6445c,0x2df5cf42df1446bb,0xab93b3b9115c5c05,0xf5449d9b9bab5b5b,0x77bb7f942df45570,0x1b5cfd1b5c5c7b7,0xb5cb1f5c05c042df,0xe5c1af5c442df4b4,0xf9d70f0e9d70ffc2,0xf9d9bd42df9b942d,0xffb1e6b0e9cd9970,0xf0cfb0cf6fb6f90d,0xacd0cfba9b0cf90d,0xbbbbfb252df152df,0xe96b2e96fb9bfb2c,0x2e90d1df9967e964,0xb352df2b2e6b0e96,0xb6b0b6b2b6b0b6b2,0x2dfbbbb60e95e6b0,0x2df69b9b552df645,0xb49b5bb5bb450f65,0xf3b9b4b9b4b9b3b9,0xa0a00cfbbb9bbb50,0xb0b6b2b6b5e90cfb,0xb5bb400e92b6b0b6,0x3b04b04b03b0405b,0xb00fb00fb1e6b1e9,0xfe90fb0fb0bbbbf,0xb663e0bbbb09e6b0,0x73bb8bb13c1bb9bb,0x1d5b5bbb8bb62c73,0x9bb9752dfebbb449,0x8845540bb6bb44bb,0xb3b9bb93b83b98bb,0x86b1b6b1b8bb2e8b,0xeb0e864b4beb8eb8,0x852df7eb388ebeb8,0x52dfbbeb49433eb7,0xb0e3b80e9bb4bb49,0x8eb881b6b6b1b99b,0xb13c1a52df4b4beb,0xb8bbeb81cf2cbb8b,0xbb452dfbb1d5b5bb,0xb8bb8844bb0e5840,0xb8bb1e81d1df0e8b,0x7b77bebeb3e8eb8e,0xe1b4b4b6673730e7,0xb03b9693b63b9091,0xf009b6552df69b03,0xb1b4b6db0fececa0,0xbf663b9693b63b91,0xb61b1b6d0e4ba0f1,0x60e86eb4b4b1e1b6,0x2df61e4b6b52dfeb,0x3367d52df7634bc5,0xe903b3b63b3b6996,0xb4b1e1b9960e3b60,0x77b77b4b6eb88eb4,0x1e1b4b4b64b660e,0xc9d609b6652df69b,0xf661b1b4b5c9dfcf,0xb1b5c0e4b41f3d1d,0x1714be52df0e4b64,0x787373e7f2cbb8bb,0x5b1b4b4b2c4b4b2c,0xb4496bb50fbb1b5b,0xb0e580e43b559553,0x83b98bb81b4b844b,0xb882bf883b9bb93b,0xb4b4b1b82e1b82e4,0x52df8ebeb650feb1,0xb84b4be52df4b4bc,0xc1bbb2e81ebb83e4,0x1eeb2af2e2c1bbcb,0xbbbbb1b0e4beb2e8,0x3b858553b881ebb1,0xb2e81b8bb85850e8,0x1e83b8bb883b3e8b,0xbc1bbc1b1e85d1df,0xeb1e81b8eb1beb1b,0xe4b86e4b1e8eb81e,0x7b89e4b3b4b3b3b0,0xb1e1bbb2e8bb7bbb,0xe4b1e8a5f77b72c7,0x88585881ebb1e1b0,0xe81e1b7e8bb2e81b,0xc3a30c2e31e3beb6,0x3b1e4b1e802e3a30,0x3b04e3b092e3b92e,0xb1b2b1b1e3b4b4e,0xb1e81e1b0b1b2b1b,0x8585588480e3b1e4,0x84b4b94b90e4b440,0x52dfa630c37e4b1e,0x2e3b93b0c0c33a3f,0xb1b0b1b0b1b2b1b9,0xe4b485858480e3b2,0x6e31e3b4b4b94b90,0x1b00fe3b1e4b1e86,0x7e4b1e81e4b1e81e,0xb677b767b1e1b1e9,0xf6a70c7ba70c60c7,0x91e4b77bbb7b062d,0x1b0b1b2b2e1b08fe,0xe91e4b1e1b0b1b2b,0x5bb463e4b6bbbb60,0xb3b4b3b0e4b465bb,0xa70c7b1e1b1e93e4,0x7b077b707ba70c7b,0x6e905e91e4b77bbb,0x1b0b1b2b1b4bae90,0xe91e4b5e1b0b1b2b,0xb0e4b405bb5bb400,0xb0bbbb04b4b3b4b3,0xe5241df6e11e97e4,0x91e50e983e91e4b1,0x51e4b3e51e1b4b2e,0x1e5b1e93e51e4b1e,0xe42cf77b71a0df7b,0x5b1e91e45e91e4b1,0x1e4b1e41e4b1e41e,0x1e4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w357,w145,w0,w1,w2,w20,w56,w113],[w357,w0,w1,w2,w20,w173,w56],[w0,w1,w189,w20,w56,w113],[w0,w359,w1,w20,w56,w113],[w0,w1,w2,w20,w360,w56,w113],[w0,w467,w1,w2,w20,w56,w113],[w300,w0,w1,w2,w167,w20,w56,w113],[w161,w300,w0,w1,w2,w20,w56,w113],[w0,w1,w29,w20,w22,w56,w113],[w63,w0,w1,w29,w20,w56,w113],[w0,w1,w29,w2,w20,w56,w307,w113],[w468,w1,w2,w20,w56,w113],[w232,w0,w1,w20,w22,w56,w113],[w161,w0,w1,w2,w20,w22,w56,w113],[w0,w1,w2,w20,w469,w56,w113],[w270,w1,w2,w20,w56,w113],[w37,w24,w0,w1,w20,w56,w113],[w37,w0,w1,w2,w20,w56,w307,w113],[w0,w361,w2,w20,w56,w113],[w0,w362,w2,w20,w56,w113],[w0,w1,w2,w20,w363,w113],[w0,w1,w2,w80,w20,w113],[w0,w1,w2,w20,w56,w364],[w0,w1,w2,w365,w20,w56,w113],[w0,w1,w2,w365,w20,w56],[w24,w0,w1,w230,w20,w56,w113],[w0,w2,w98,w20,w56,w113],[w57,w0,w2,w20,w56,w113],[w0,w1,w2,w20,w470,w56,w113],[w99,w0,w1,w2,w20,w56,w113],[w0,w1,w86,w2,w20,w307,w113],[w0,w1,w2,w102,w20,w56,w113],[w367,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w56,w87,w113],[w161,w0,w1,w2,w20,w56,w87,w113],[w0,w1,w2,w20,w56,w258,w113],[w0,w1,w2,w20,w369,w56,w113],[w0,w1,w471,w2,w20,w56,w113],[w0,w1,w2,w263,w20,w56,w113],[w232,w63,w0,w1,w20,w56,w113],[w63,w0,w1,w2,w167,w20,w56,w113],[w161,w63,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w271,w56,w113],[w273,w0,w1,w2,w20,w56,w113],[w0,w1,w230,w2,w20,w56,w307,w113],[w161,w0,w1,w230,w2,w20,w56],[w0,w370,w2,w20,w56,w113],[w371,w0,w2,w20,w56,w113],[w0,w1,w2,w472,w20,w56,w113],[w473,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w372,w113],[w373,w0,w1,w2,w20,w113],[w0,w1,w2,w20,w275,w56,w113],[w0,w1,w2,w276,w20,w56,w113],[w232,w0,w1,w2,w20,w56,w307,w113],[w232,w161,w0,w1,w2,w20,w56],[w0,w2,w20,w374,w56,w113],[w375,w0,w2,w20,w56,w113],[w474,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w109,w20,w307,w113],[w308,w0,w1,w2,w109,w20,w113],[w475,w1,w2,w20,w56,w113],[w0,w1,w376,w20,w56,w113],[w192,w0,w1,w20,w56,w113],[w0,w1,w2,w167,w20,w56,w307,w113],[w0,w1,w2,w20,w56,w307,w113,w165],[w224,w0,w1,w2,w20,w56,w307,w113],[w161,w0,w1,w2,w20,w56,w307,w113],[w354,w0,w1,w2,w20,w307,w113],[w0,w1,w2,w20,w56,w377,w113],[w0,w1,w2,w20,w56,w476,w113],[w110,w145,w0,w1,w2,w20,w113],[w110,w0,w1,w2,w20,w173,w113],[w405,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w176,w56,w113],[w145,w0,w1,w2,w167,w20,w56,w113],[w145,w0,w1,w2,w20,w56,w113,w165],[w224,w145,w0,w1,w2,w20,w56,w113],[w145,w161,w0,w1,w2,w20,w56,w113],[w145,w0,w1,w2,w20,w113,w453]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 530) (nx := stop_x_7) (decHints stop_P 4940 [0x9bb9162dfebbb449,0xbbb8bb1bb3c144bb,0xe5840bb6bb1d5b5,0x33eb0e7eb38844bb,0x881b6b6b1b93b3b9,0xeb862c64b4beb8eb,0x8eb8eb0e8bb88bb8,0x87e4b83e4bebeb3e,0x1e84b4b54b550e4b,0xb3af77b72c7b1e1b,0xe8bb5e872e877b77,0xb85e1b3e83b883b0,0x4b1e8eb81eeb1e81,0xf7f2e31e0b1e3b0e,0xb85e3b3e0b1e31e8,0xb262df1e89e0b2e3,0xb1e2b1e8362df1b1,0xb1e31e83cf2e31e3,0xe81e1b1e89e3bde2,0xc30c34af7e32e3b1,0x2df462dfa30c3a30,0xe3b02f3b1e31e856,0xe3b90e3b694e3b62,0xde0f7d63b62e3b85,0xb7d2bdc0b7d2bdc7,0x80e3b7d67ddc1e80,0x762df0e6662df61e,0xb64b69dc48585848,0x30c3a30c31e89dc4,0xb1e31e806e31e3ba,0xb00b02b092e3b93,0x485858480e3b2b0,0xfe3b904b04b09,0xe01e87d67d61e81e,0xb4b4b7b777b1e862,0x3b1e1b262df1b6d1,0xc09093b63b9693b0,0xcec6d0066662df6d,0x667373774b6d00fe,0x63b9693b63b91b1b,0x1b1b0e4b6d00f6d6,0xe86eb4b4b1e1b6b6,0xb3b661e4b6ebeb60,0xf7633b3b09969963,0x960e3b693367862d,0x6eb88eb4b4b1e1b9,0x5c1b4b4b7b777b4b,0xf6dc01e1b362df1b,0xf5cfc5c6066762d,0x1b1b64b66774b5c7,0xb1b0e4b5c70f5c66,0xb02b2b1e6b0e4b64,0xb3e0b02cb20cb0e2,0xb1e6b1e2b1e1b1e5,0xb1e1b1e5b1e0b6b0,0x962df0b2b2b0b2b2,0x1b1e5b3e2b1b3e2b,0x1e0b1b2e0b5b0b1e,0x2b0b2b6b6e0b1e5b,0xe2b0e0ba62df0b0b,0xf2b2b1e6b1b2e0b0,0x22a0dfcb0e2b2a0d,0x2b1e1b1e5b4cf2cb,0x6b5b5b1e6b2b6b1e,0x2b0b2b2b1e1b0e5b,0xe2b1b0e2b52b52b,0x1011e5b1e1b1e5b,0xb23c2cb200cb5b1e,0xb6b5b7c5b7c8bb8b,0x5505441e5b0ab6ba,0xb05b5b604c00e5b4,0xb2b7c2b5b5b8b0e5,0xe5b7c0b5b0b2b0,0x7c1b1b65b7c01e5b,0xacb0ca1e0b6ba6ba,0xcbacba5ba5ba0ccb,0x1e6b1e5b1e6b1e0b,0x5bcd773c1e5b9e0b,0xb2b09e2b3c2b2b1e,0x6b0b3e2bb62df0b2,0x5b3e0b62cb26cb1e,0xb6b0b1e6b1e1b1e,0x5b0e2b1e1b1e5b1e,0xb2e0b5b0b62e1b1e,0x2dd26cb1e5b3e0b1,0x62b6b7d7d6bcbcb6,0x2b0e1b2b2b1b0e0b,0x4b0b0b1b0b0b4b2b,0xc1b05bbcbc5b2b2b,0xd8b77b7667b661b3,0xe1b8bfd5c8b3c1bc,0xb01b1b61e1b01b00,0xb1b8bfd8bfc8b0e1,0xb1e6b1b4b4b1b4b8,0xbdbcbdb8bcb1b2e0,0xbadb0ccba6c0ccb8,0x92e6b1e0b1e1b1e5,0xb1e5b3b6b96b3b6b,0xe0b2b2e0b1b0b1e1,0xb0b0b1b8e0b1b2b2,0xb2b1b4b1b2b1b4b1,0xb55b45b8b2e1b1e5,0x60f1e5b0e0b45b55,0x3ca0c3c1e2ba60fa,0x1ba1ba60fa60f0ca,0x3c4d891df3c1e2ba,0x1e1b90f4d9d1df4d,0x90f3cc62df3c9e2b,0xb962df0b2b2b5e1b,0xb2e2b0b2b2b6b8e2,0x6e0b20b0b1b2e2b5,0x1e0b1b1b6e0b0e2b,0x1e5b02cb20cb1e6b,0x1e1b1e5b1e6b1e1b,0xc7c11e5b1e1b1e5b,0x88bb117c3cc62df3,0x45b0e57c40e5b0bb,0x40b552b550b442b4,0xb8b3c5b5d7c4c7c4,0x2cb260f7ccb5b3c8,0xab6bab6b5b7c27c,0xb2b0b2b7c2b2e5b,0xe5b05b5b7c5b0b5b,0x3b7c1b1b5d5b7c01,0xe8a41df2e31e0b1e,0x9e3b1e0b3b0b1e31,0xe91e860601e89e0b,0xcb03a0dfcb1e0b1,0xb3ccb3ccb1e5b5cf,0x5e0b5b2e0b9e91e0,0xb1e81e5b60601e5b,0xe11e5c41df2e11e0,0xb1e81e51e81e0b1,0x60601e51e0b3e51e,0xcb1e41e0b1e6b1e5,0xcbd41df0cb04a0df,0xe41e0b6b0b3ccb3c,0x5e45e0b1e45e6b1,0xdf7b1e0b1e6b606,0xb1e5be41df77b75a,0xb1e6b1e0b1b0b1e4,0xb0b1b1e0b1e4b1e5,0xe5b1e0b4b2e0b5b0,0xccb1e0b1e6b5e4b1,0xb06cba3c0ccba3c0,0xc2e1bcb1b1e5b60c,0xb96b3b6b96b1e0b3,0xb6b1b1e5b1e6b3b6,0xb2b0e0b2b0b6b2e1,0xb1b4b1b2b1b00fe0,0x5b55b55b45b2b1b4,0x2e1b01b1e5b0e0b4,0xccb1e0b1e6b5e5b6,0xcb06a0dfcb3ccb3,0xb5e6b1e0b1e5b08f,0xe5b061b1b9e0b1e5,0x2b0b2b6e0b20b0b5,0xb4b6e0b0e2bb62df,0x6cb1e2b1e6b1e0b4,0xe2b1e1b1e5b62cb2,0xe1b1e5b1e6b2b6b1,0x2b2b5b5e2b62b2b1,0xb1e5b62e1b1e5b0b,0x1e45af2e31e3b1e2,0xb441e2b3b2e2b1e3,0xb1e41e3b1e2b0e42,0x2e41e1b0e48441e3,0xe91e41e91e2b1e98,0xdffb0e2b5b2b2b1,0x1b1e4151df2fb28a,0xb2b2b1e45b2e2b1e,0xc1e41e1b1e40e2b5,0xc0e2b5b2b2b2eb21,0xcbc0c1c8b21c28b1,0xd62dfbca20c1ca20,0xcebbc1e2b1e1b1e4,0xbeb9bc3beb9bcebb,0x2b5b4e2b1e1b1e43,0x45b2b2b50e2b52b5,0xb6e40e2b5b2b2b1e,0x4b1b4b0e1b5e41e1,0xca2a20c1c1e41b1b,0xb903beb3beb900c1,0x1b4e403e452e2b52,0xb21c1b1b4b1b4b0e,0xe4021c201c1e2b2e,0xeb02b5b1e2b1e1b1,0xe43e2b1e1b1e4eb0,0x1e1b1e400e41e2b1,0xe10e41441e81b2e4,0xe4848441e13e58b8,0x2e45441e81e57e81,0xb8b5b0e4bc445440,0xb1e5b0b50b3e51e5,0x890df51e8b0e45b8,0x1a10c11e0b1e81e5,0xb1e11e502e1a10c,0x51e83b8983b8981e,0x2b0b40b2b0b1e81e,0xe51e0b3e53e0b40b,0x604b04b0e042e541,0x2df10c11e51e03e5,0xc0c11a1f62dfae6,0xb2b0b983b83b898,0x42e541e52b0b40b4,0xd4b1d4b8d072df1d,0x2e11e0b1e8172df8,0x81e0b1e11e5351df,0x50b53e0b2e82e51e,0xf8b8d8b3e51e0b1e,0xb8b8b21211e5272d,0xb8b6b88b86b77b77,0x6decec00f00fec86,0xb2b1b2b0b8b0b2b,0xb41b1bec1bec0e1b,0x558b01d0448b0e58,0x1b8b372df1d8b550,0xe1b8b0e1b8b08b0,0x2df2472df11b4b4b,0xb2b6b886b11fc257,0x2df45541b1b2b0b0,0x55fc556072df1d67,0x77b6cffc1b8b61d6,0xc70f70ffcdd1b77b,0xbfc1bfc0e1b5cfc5,0x1b8b272df0fc01b1,0xb1b4b772df1bfc2e,0xf2e11e0b1e81b4b4,0x10c1a10c11e5551d,0x882e51e81e0b1e1a,0x1e0b3e83b8983b89,0xb0b40b2b0b1e50b5,0x6c01d1e53e0b40b2,0xb072df1d06c872df,0xe540e545772df2e1,0xcbaa0df2e0b1e6b8,0x751df8bcb8baa0df,0xcba7c0caa0df0ccb,0x4a72df972dfadd0c,0x6b1e0bddcbddcb1e,0x443b6b96b3b6b92e,0xa62df0b1e6b0e46b,0xb50ba62df2b4e0b,0xb40b1e450b50b2b,0x5d8b6e40bb72df1e,0x72df5d5e4c72df8b,0xe72df7c4b5d4b7cd,0xccba00ccb1e6b1e4,0x400cb00cb1e0ba00,0xb3b6b96b0cb0cb1e,0x6b1e0b6b0b3b6b96,0x50b2b0b1e6b1e41e,0x4b0e08e42b0b50b,0x41e0b1e43e0b604b,0x2e0b1e6b1e41e03e,0xa7c0ccba6c0ccb1b,0x7cfdbcbdbca0dfcb,0x6b96b1e0b1e1b1e4,0xb441e6b3b6b96b3b,0xb2b0b6b2e1b0e46,0xb0b50b1b2b0b50b5,0xb2e0b40b1e41e0b1,0xcf72df6c07c0b0b1,0x2e1bce406ce72df7,0x2b0b2b2b3e4082df,0xe2b6b5e2bea0df2b,0x2b52b52b2b182df2,0x72df0b0b6b7e0b0e,0xb1b2e0b0e2b0e0bb,0xcf2cb2ea0dfcb1e6,0xb5b1e6b1e1b1e5b8,0xb1e5b1e1b0e5b6b5,0x777b1e5b282df2e1,0x1beca0f6d6d11f7b,0x48b4382df8b7c404,0x4b0e1b08b8b0e07c,0x8b8b21211b8b1b4b,0xb8b6b88b86b11f1b,0xb8b0b2bb0f42f86,0xec1b8b1b0b2b1b2b,0x8b448b0e58b43e1b,0xdf67c644fd8b1e1b,0xdf1446e72df7c482,0x1fa0df2682df2582,0xb0e0bbd2b6b886b1,0xb8b45541b1b2b2b1,0x41f5c5cfd7b777b1,0xe1b0fdc72df01bfc,0xfd082df1bfd0e4b1,0x1bdd1b9cffa0df1b,0xbfc1bbd1b9d81ffd,0xf0e1b8b282df3e1,0xe2b8b2b2b260f26,0xc60f8b260f28b60f,0x8ba20c60fa20c8b0,0xe1b260f260f782df,0x6c98b68b8b61e2b1,0x2e1dfdc3b8b96c3b,0x64e2b1e1b730dfdc,0x63e2b1b3e2b67e2b,0xb56c48b3e1b8b68b,0xb1b4b1b0b1b46c58,0xa2a20c01e1b0b1b4,0xe2b903b03b0900c0,0xb1b0b1b405050408,0x200b0b01b4b1b4b1,0x20200202001e2b20,0x1dfdc1e01e2b1e1b,0xe2b1e1b730dfdc3e,0x3c12e1b03e1b1e0b,0xb5b7c8b8b7c5b3c1,0x8bb27c27b260f7c7,0xcab6bab6b5b7c8bb,0xb0e57c407c8b05b7,0x52b556c2b7c2b445,0x7c5b5b882df7c6c5,0xb2b0b2b7c2b0e5b,0x7c0e5b7c5b5b0b5b,0x5b7c7c5b8b8b0e5b,0x6dbdddb67c4b4b5d,0x1b1b6982df681f8b,0xb61e1b0b1b0b0b6,0xf69d0e4b1b1b0b1b,0xc1b1bdb6db66a82d,0xdb8b60e1b8b2e1b3,0x65e1bdb6db68bdb6,0xd81f6e1df9d68b8b,0xb66e1b04e1b0e4b9,0x1e0b1e98b68b61e1,0xb51df77b72b0df7b,0xb9e91e0b1e4b1e5b,0xe4b1e5b5e0b5b2e0,0xe0bae3b2e0b1e3b5,0xb1e4b1e8acf2e31,0xe0b1e6b5e4b1e89e,0xb7ba70c7ba70c7b1,0x5b077b7b73b0df07,0x6b1e0b1b0b1e4b1e,0x1e6b3b6b96b3b6b9,0x2e0b2b0b1e4b1e5b,0x5b0e0b1b4e0b1b2b,0x55b45b4e0b4b2e0b,0x2b4b2b0e4b45b55b,0xc7b7e4b1e5b4b4b,0xc0c67ba7b82dfa67,0xb96b3b6b3b6b96b0,0x45b0e0b2b2e0b2b0,0xb2b0e4b45b55b55b,0xb1e0b1e6b4b4b2b4,0x677b7b74b0df67b7,0x1e6b1e0b1e4b1e5b,0x1e5bde0b1e4b1e5b,0xdf7b1e0b1e6b7e4b,0xe4b1e4ccf77b75b0,0x1e41e6b1e0b1b0b1,0x41e0b1e41e0b1e4b,0xe804fe51e41e4b1e,0xb1e4b6af2e11e0b1,0x4b5e0b1e4b1e81e0,0x267b1e2b27b27b1e,0xc7ba20c60c7b627b,0xb27b27bc82df6a20,0x963b692e61e2b1e4,0xb9d81f8e1df9d3b6,0x3e4b1e607fe2b1e4,0x4b0b0e4b46565646,0x1e2b27b27b3e4b0b,0x207ba20c7ba20c7b,0x2b1e4b27b27b027b,0xb03b0902be81df1e,0xdfb0f1e03b090903,0xe2b1e4bb0f42f9e1,0x182df6e2b06e2b01,0x5500400e2b4b2e2b,0x4b0b0b1e4b440050,0xb04e4b1e04b04b0b,0xcbb88bb13c3c11e4,0x57c5445b07c605b7,0x552b557c2b7c2b45,0xc665b5bd82df7c7c,0x27c27b27b7c7b5b7,0xab6bab6b5b7c5b7c,0x2b5b5b8b5b5b7c5b,0x7c0b5b0b2b0b2b7c,0xc5b64c0e5b7c2e5b,0xb4b7c4b4b4c5b7c7,0x4b1b6e4b3c4b4b64,0xe67b7677b1e4b02e,0x4b1b0b61b0b0e1b2,0xb1e1b77b77b1e60e,0xe1b77b77b677b767,0x1df9d1e61bf81df1,0x5e1b61b1b9d81fce,0x3b7af6e31e6282df,0x3e3b1e5b1e31e41e,0xe48441e3b1e5b1e4,0x82e41e3b1e460600,0xffb1e5b1e91e49e9,0xfb1e418f0fb08b0d,0xe5b1e41e5b3cfb3c,0xc0c1c1e460601e41,0xb3beb960c1ca3ca3,0xb5b0b5b2b5b963be,0x4504b64b6502b5b0,0x1c1e5b3cebeb1c8e,0xc3c3c1c1e4601c06,0x4eb6eb01e5b3c3c1,0xb1e41e5beb6eb61e,0x83e46006001e43e5,0x502e10e41441e11e,0x1e4848441e81e13e,0xb45b1e41e81e51e8,0x5445441e5b3e51e5,0x651e03e4644e82df,0x655f82df45400fe5,0x41441e11e80e40e5,0x48441e81e162e10e,0xe5b45b1e45e81e48,0x8a1e60e44b445445,0xe50c1a10ca1a1a8a,0xc21e81e55e81a1a1,0xc1e5bc2721e53c2b,0x11e2b1e81e5cd773,0x81e2b1e11e58af2e,0xb1e51e2b1e81e51e,0xe0b1e51e1b1e51e2,0xdf2e11e82e0b2e59,0x82e51e81e11e5261,0xf192df092df1e52e,0x1011e5392df292d,0xbb3c3c77b7007b2e,0xf00fec8bb0bb808,0x7c5b05b06decec0,0xb8b1b8b8b5b492df,0x92dfec8b1b8b1,0x592dfec04400e504,0x1e04c0ec0ec0e060,0x7b3c3c0e64b4b0e6,0x13c3c74c77b77b4c,0xc692df4c3c13c14c,0x4cbb9b4c9bdc50f4,0xc1b4c8b84c8bb8bb,0x192df4c6c1b6c1b4,0xc5b792df4c7c4c8b,0x4c64c04c05b4c5b7,0x44c4c004c64c04c0,0x2df4c4c54c54544c,0x44c44c4b4b4c4b89,0x10054c544b454b5,0x7c5b5b0bb88bb10,0x92df4c045505440e,0x77b77b07b1e04c09,0x9b4c9bdc50f4c73c,0x6c1b6c1b4c1b4c8b,0x4c04c0e0292df4c,0x4c4b4b0e4c004c0e,0xbb1163ca92df3c61,0x4c4c7c5b5b7cbb88,0x6554b4464460e564,0x7b3c3c6600444b55,0xfc3c3ccdcd77b766,0x8b8b5cfc5c70f70f,0xdffcfd1bfc1bfc1b,0xc0fc6fc06068b392,0xb92df6fc66004c04,0x883e414464b4b64b,0x92df54402e45b6e4,0xe13e566e11e8544c,0xe51e5b3e81e55e81,0x6564c4c60e41e5b3,0xe5361df6e11e81e5,0x81e1a10c1a10c112,0x3b8983b89882e55e,0x890df5bc5dbc63e8,0xc2b4c0b4c2b5d1e5,0x1e565bc4c4c5d0bb,0xc64b0f4b4c44c4b6,0x45b92df64c892df4,0x11e82e564e5642e5,0xa10c1a10c11e566e,0x983b8981e55e83e1,0xb61e506bc03e83b8,0x8b60bbc2b4c0b4c2,0x4b4c401e5bc64c4c,0xe5456004c004b640,0x155e82df4548e540,0x56550e45b5e582e5,0x6e11e862e45de40e,0x551e05e5b9e81e10,0xf451e45b5e582e51,0xe11e80e54b55c92d,0xe81e45e81e11e466,0x46441e5b1e41e5b3,0xeba1c54464c4c60e,0xca1ca0c1a5ba5ba,0xfeb3c1e5ba7a71e4,0x77852df1e4eb8b1d,0x1e41e5b1e41e5beb,0xcebeb1c1e4cd773c,0x61c69b0df1c1e5bc,0xcd0c1cacd0c1cdcf,0x5b61c61c0e4cd44a,0x92dfeb9b1dfeb61e,0xf443beb98d3beb9d,0xb6eba52df0e4ee1d,0xb0b5b0b5b2b2e5be,0xe40b5b2be92df2b5,0xb658d4b61e5b45b1,0xf92df66461e45ec4,0x46ae460e40a2df66,0xf07b073c73c7b1e,0x1b8b8b1ba0f6d6da,0xb60e0ec992df0b0f,0xb808bb2e010164b4,0xb0ffe1df81a2df0b,0x5b2a2df01d5b05b0,0x604400e504008b8b,0x7cd7b660060e0ec0,0xbdc9b9bdc7b7b60e,0xb66004c4c1b6c6c1,0xb5464f92df68d0e4,0x11e3c6656544b454,0x1df3a2df63c13c16,0x8bb84a2df6bb8d0f,0xb5a2df61d60e8b86,0x604c04c05b65b1d5,0xd0e0565454642e60,0xbb88bb1001592df8,0x5505440e01d5b5b0,0xc7b7b00e73c7b604,0xc1b6c6c1bdc9b9bd,0x1df1e064b4b60e04,0xe62e04c08b8b8d1f,0xb56544b454b54640,0xc5c9d67b67cd7cd7,0x6fc1bfdfd1b41f5,0x10a2df69d0e4b660,0x8bb1163c6a2df3c6,0x564661d5b5b1dbb8,0x3bf1e3c66004460e,0x606060fc060e8b9d,0x2df54462e45de40e,0x12e51e166e11e8f8,0xe55b55e5b82e59e8,0xe41e5051e61]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w1,w2,w167,w20,w378,w56,w113],[w0,w2,w167,w20,w378,w56,w113],[w0,w2,w20,w378,w56,w113],[w182,w0,w1,w2,w167,w20,w56,w113],[w182,w0,w2,w167,w20,w56,w113],[w182,w0,w2,w20,w56,w113],[w0,w1,w167,w20,w163,w56,w113],[w0,w1,w20,w163,w56,w113],[w141,w0,w1,w167,w20,w56,w113],[w141,w0,w1,w20,w56,w113],[w0,w1,w2,w167,w20,w56,w379,w113],[w0,w1,w2,w167,w20,w379,w113],[w0,w1,w2,w20,w379,w113],[w183,w0,w1,w2,w167,w20,w56,w113],[w183,w0,w1,w2,w167,w20,w113],[w183,w0,w1,w2,w20,w113],[w161,w0,w1,w2,w167,w20,w56],[w0,w1,w2,w167,w20,w56,w165],[w0,w1,w2,w167,w20,w173,w56,w113],[w308,w0,w1,w2,w167,w20,w56,w113],[w269,w1,w2,w20,w56,w113],[w0,w380,w2,w20,w56,w113],[w381,w0,w2,w20,w56,w113],[w0,w1,w143,w20,w56,w113],[w382,w0,w1,w20,w56,w113],[w0,w1,w2,w20,w383,w113],[w384,w0,w1,w2,w20,w113],[w224,w161,w0,w1,w2,w20,w56],[w161,w111,w1,w2,w20,w56,w113],[w111,w1,w2,w20,w56,w113],[w285,w161,w0,w1,w2,w20,w56,w113],[w297,w161,w0,w1,w2,w20,w56,w113],[w437,w161,w0,w1,w2,w20,w56,w113],[w286,w161,w0,w1,w2,w20,w56,w113],[w304,w161,w0,w1,w2,w20,w56,w113],[w161,w0,w1,w2,w20,w173,w56,w113],[w308,w161,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w140,w113],[w477,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w478,w20,w56,w113],[w479,w0,w1,w2,w20,w56,w113],[w0,w385,w2,w20,w56,w113],[w0,w386,w2,w20,w56,w113],[w0,w1,w2,w20,w480,w56,w113],[w0,w1,w2,w481,w20,w56,w113],[w0,w1,w193,w20,w56,w113],[w0,w1,w388,w20,w56,w113],[w0,w1,w2,w20,w389,w56,w113],[w0,w1,w2,w482,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 530) (nx := stop_x_7) (decHints stop_P 2753 [0xb77b77b0e03031e0,0x3b7a2df06d0e01e8,0x6d00f6d00f3e03b0,0xa2df0ab7d07d01e6,0x96d0e08b1b8b1b08,0x4b60ebeb00e80eb,0xdecec00f009b004b,0x30e032e064b4b66,0x8b09a2df07d05fe,0x1e65e8b3e0aa2df,0x8800eb097a2df2e,0x7e0600ba2dfeb008,0xe66d00f6d00f1e06,0x1e81e3b561df6e35,0x1e81e3b08b7d01e3,0x601e81e3b7d67d8b,0x7b777b1e85e3b60,0x4b3b06d1b8b8b1b0,0xb6b0fececa0f4b00,0xb0e0fb0fb1e064b4,0xe07a2df06d9091e8,0x42dfa0f202dfa0f4,0x2df08c6b06b01e66,0xa2df00ebb1e06bca,0xe8b3e06060ea2dfd,0xa0f1e03b07a2df01,0x1e60b2dfa0ffa2df,0xb01fe0fb0e0fb2e0,0x6b01b2df08b06b06,0xfbb4e01e61e8b1e0,0xdf3b2df00bb02b2d,0x1e61e063e06004b2,0xcb0dffb1e6b02fe9,0xb3cbbbbfbecf0fb0,0xbbbb09e6b3cfb3cf,0xbb5b2df60601a2df,0xee0cb0e0cb2e0bb6,0xa2df07d06b001b1b,0xf1e8b3e06b06b09,0xb1b6b0f42f302dfb,0xfbc005b02b3e1b61,0x6005b5b1e06b2d,0xe1b01b1e01b1b,0x61b1b661b1b61e8b,0xf0cb0db0dfcb1e6b,0x1bcb1e5b1e0b761d,0x1e5b1e0b1e6b3c1b,0x1e5b1e0b6b1b1b6b,0x1b1e5b5e0b61b1b0,0xe024e09e1b0b07e,0x8a2df0e01e1b7e02,0x2df0ca2df0aa2df0,0xf402df7c1df3e01b,0x1e04e1b742df132d,0x2df1e08b2df7b2df,0xb2df1b01bab2df9b,0xe2b1e1b03e1b1e0b,0x202eb0df0202002f,0xfdaf01e1b2020fcf,0x2df502dfb8f0ab1d,0x92df01e1b842df23,0xbb2df2e1b2a2df04,0x77b77b4e01011e1b,0xec00f8bb0bb808bb,0xc06decec00f00fec,0xe8b07b2df07cbc0b,0xc0553e08b1b8b1b1,0xb1e0604ec0cb2dfe,0x4b2e61e04c004b04,0x8bde010e016e064b,0x2df0bb08080bb01e,0xfecec00f1e0802b,0x6b2df0bc0e01e60,0x61e8b3e08b2df08b,0xe06004cb2df2e01e,0xaf6e11e81e61e063,0x1e81e55e81e11e59,0xbc6bc8b1e508bbc0,0x7b777b1e560601e5,0x8b8b1ba0f6d6da0f,0xb6004b004b50ec1b,0xb0eb5e01c01c64b4,0xfeb3b2df0da2dfe,0xb0b0f332df602dfb,0x8b5b9b2df01d5b05,0xcb2dfec0440e01e,0xf1e01e60062e061e,0xbeb2dfb0fdb2dfb0,0xe61e050cb2df01e8,0x8b9e01c0e01c6e01,0xdf0ba2df0eb0e01e,0x61e0eb04b2df0ea2,0xdf08b05b05b0e01e,0x62e01e61e05b0ab2,0xbeb1c02fe41e0600,0xc0fb0df1c1e5b3ce,0xe5b3c1c3c1caaf01,0xb52dfebbb1dfeb01,0xc0060605e5beb6eb,0xe4b1b661b1e60e03,0x1b1e01e60e4b0c0,0xe01b8b8b1bde01b0,0xb942df4bfd8f62f7,0xbb2df01b1b001b1,0x4b8b1b8b1b01b01b,0xb1e1b77b77b7e00e,0xb077b707b777b777,0x7e01e1b3e4b77b77,0x2df532dfa02dfc8f,0xbae1b00e1b3e4ba4,0xfb2df4b04b3e06e4,0x6671714e4b04b1e0,0x6bb868bb0e77b77b,0x6da0f6da0f85b2df,0xb4bc52dfb0fb02df,0x3e1b5b0e1b5b65b1,0xe465505564404b4b,0xf4c604b64460e560,0x60e4b0e604c00c2d,0x777bec1e4bec4b4b,0xbec1b00fec6dec7b,0x4645051e1b1c2df1,0x62c2df68d0404565,0x671714bec4b4b006,0xec8bb6bb868bb776,0x5b0e1b5b65b1b00f,0x4460e5644b4b1b1b,0xe4bec60e4b664b6,0xb0ca1ba1ba7ba7ba,0x1e4b7ba7ba0c7ba7,0xcb1df1a1df3c1e1b,0x32dfe02dfbc1df3c,0x4b5e1b1e4bb42df6,0x3a2df3c692df3c1e,0xdf7b1e1b1e95e4b,0xbbb7bb61df77b70c,0xe4b5e1bde91e4b77,0xb5e4b4a2dfbbbb61,0x1e8c61df6e302fe3,0x81e4b1e81e1b1e4b,0x1e2b27b27b5e4b1e,0xd61df27b21c0df7b,0xf61e2b1e4b27b27b,0x2dfcc1df698f2a1d,0x1e4bc42df732dff0,0x5a2df6792df69e2b,0x7b1e6b04fe0b5e4b,0x1e5bb5f77b72c0df,0x1e4b1e5b1e6b1e4b,0x5b77b77b5e4b1e5b,0x28f77b73c0df7b1e,0xdfeb61e5b1e4b1e4,0x1e5b1e4b1e4ebeb1,0xe41e4b1e41e4b1e4,0xbbaf6e11e802fe51,0x4b1e1b1e4b5e81e4,0xe4b04b4bfb2df67e,0xc77b1e4b04b4b1b9,0xe4b1e1b1e607b73,0xb7b1e1b77b77b1e6,0x7b077b7b74c0df07,0xdc1df1e01e1b77b7,0xbd42df832df312df,0xc2df60c0e61e05e1,0xe62db664c2df0e63,0x2df60e72db5c2df0,0xe3c667c2df0e66c,0x3c763c7db7db7676,0xdb3c773c0e767667,0x3c663cdb291df48f,0xfa32df512dfec1df,0xb3cdb63c6776f42d,0xddb582dfdb472dfd,0x3c3c63c63cdb677d,0xa8c2df677673c0e7,0xca0c3ca2a2a9c2df,0xabc2dfaac2df0ca3,0x2391df381df2a7a7,0xdf3cfb1df5a1df3c,0x2dfb32df612dffc1,0xd2862df77d52df05,0x682df2572df23c2d,0xdf3ca92df3cdb272,0xf77cc2df6773c6a2,0xcd7cd7b3b65cdc2d,0xf1bfdfd1b0e67b67,0x9dfcfc9d652df641,0x3c2df66fbc5f641f,0x8c9965c0e6fbfb66,0xbbbec2df668c6b6b,0x12df6602f02f6e6b,0x965c2e681f6641f7,0x1b0e67b67cd7cd7b,0xb1b5c5cfc2dffd5c,0xf5cfc5c762df65c1,0x2df6636a1df65c70,0xe63b3b65c33664c,0x88eb9b9bab7d7dab,0xf5c665cbcf5e6eb,0xb9b69b66982df667,0x7b67cd7cd7b2b1b1,0xd1e1b641f5c5cfd6,0x6cb8b1b8b9dfcfcf,0x6bcbcb6db5c2dfdb,0xe1b0b0b61b6b7d7d,0x61b61b65bbcbc5b2,0xe1b661e1b61b61b6,0x7b67cd7cd7b56fc0,0xfdfd1b41f5c5c9d6,0xf69d660d2df69d1b,0xc666c2df661c0a2d,0xb1d6ebebec2df1c1,0x5e6446fc2e61d5b5,0x46fc6e61e9d812df,0x5cfc67b67cd7cd7b,0x1d2dffdfc1b70f5c,0x2d2df6fc1b1bfcfc,0x2df661b92df6fc66,0xbc7cbb88bb11667c,0x8e6556fc4c4c7cbc,0x82dffc890df70ffc,0xdf761664c64c1e6a,0xb1bbb88bb1167cc2,0x65564464b4b1b5b5,0x4b64460e560e4055,0xc9d64b0e77b77b66,0x2df9da12df5c41f5,0xdf4c604b4e1b4be5,0xbfc2e4b2e64c00d2,0x64505464565fc1e4,0x70f5c5cfc7b777b4,0x1e1b3d2df1bfc1b,0x4b4b60662d2df68d,0x1167dc2df7614bfc,0x4b1b5b5b1bbb88bb,0x7664b64460e5644b,0x64b0e1b70ffc64b7,0xeb1c0e4bfc0e4b0e,0x66c0df1c1e5bcceb,0xc0e4cd44271df61c,0xc1ca4c0c6c0df0c1,0x1c5d2df4d2dfacd0,0xc1dfeb61e5b61c4c,0x50f0e4d12df44eb1,0xb50f3beb94c3beb9,0xb45b1e41e5beb4ce,0x5b0b5b2b6d2df2b5,0xe41e5b0b5b0b5b2b,0x64c4c0c2df62e462,0xc0e464467e40d2df,0xc1c54c4b4c4b4c54,0xb3beb900c1ca0a00,0xb5b0b5b2b5b903be,0x4b04b0508e42b5b0,0x1c1e5b0ebeb1c50,0x5b01c01c1e4001c0,0x4ceb61e4eb0eb01e,0x3e41e5b1e41e5beb,0x10c2e11e81e462e0,0xe4b1e502e1a10c1a,0x890983b83b892e81,0x2b1b1e4b1e51e83b,0x1e1b0b1b2b1b0b1b,0x404e541e51e4b1e5,0x4e54b4b44b40e4b,0xa610c11e54b53e4b,0x8980c0c11a17d2df,0xb0b1b2b1b983b83b,0xb42e541e52b1b0b1,0xe11e84b4b44b40e4,0xb1e55e81e4b1e566,0xe51e4b1e51e1b1e4,0xf6e31e3b1e53e4b3,0x1e47e3b1e4b1e438,0x41e4b1e41e5b3e3b,0xe94b2e41e4b0e484,0x77b78c0df7b1e5b1,0x45e91e4b1e4471df,0x1e4b1e41e5b1e91e,0x77b77b1e41e4b1e4,0xc7b677b767b1e5b,0xd2df6a70c7ba70c6,0x6eb61e5b1e4b1e48,0xe43beb963beb96eb,0xb0b5b2b2e5b1e4b1,0xe41e4b1e40b5b2b5,0x54b50e4b5e43e4b6,0xe5b77b77b1e44b4b,0x7ba70c7ba70c7b1,0x1e5b1e4b1e4077b7,0xeb03beb903beb90,0xb5b2b5b1e4b1e4eb,0x1e41e5b0b5b2b5b0,0x50e4b4e403e41e4b,0x4b1e400e44b4b54b,0xe11e0b1e84b2e43e,0x1e0b1e11e5671df2,0xb51e0b2e82e51e8,0xb1c2df1e51e0b1e5,0x2b1e81e53d2df1b1,0x2b1e11e5caf2e11e,0x51e2b1e81e51e81e,0x1e51e1b1e51e2b1e,0xc10c1871df6e11e8,0x2df9d2dfa10c1a10,0x83b896e82e12e5ad,0xc8dbc62e82e53b89,0xbbc2b8d0bbc2b8db,0x5bc6bc8d1e569f50,0xf0e62c2df63e561e,0xb648d44e54652d2d,0x11e8561e548d4b64,0x502e1a10c1a10c2e,0xb8983b892e81e11e,0xb02b01e81e51e83,0x6bc61e51e00b02b0,0x4b04042e541e5bc,0x1e562e03e5404b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 289 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w55,w1,w2,w20,w56,w113],[w0,w7,w1,w2,w20,w56,w113],[w0,w1,w2,w10,w20,w56,w113],[w19,w0,w1,w2,w20,w56,w113],[w8,w0,w1,w2,w20,w56,w113],[w0,w38,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w39,w56,w113],[w40,w0,w1,w2,w20,w56,w113],[w41,w0,w1,w2,w20,w56,w113],[w0,w106,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w107,w113],[w84,w0,w1,w2,w20,w56,w113],[w108,w0,w1,w2,w20,w56,w113],[w0,w172,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w113,w450],[w357,w0,w1,w2,w20,w56,w113],[w300,w0,w1,w2,w20,w56,w113],[w0,w1,w29,w2,w20,w56,w113],[w0,w1,w2,w20,w22,w56,w113],[w37,w0,w1,w2,w20,w56,w113],[w24,w0,w1,w2,w20,w56,w113],[w0,w1,w86,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w87,w113],[w71,w0,w1,w2,w20,w56,w113],[w63,w0,w1,w2,w20,w56,w113],[w0,w1,w230,w2,w20,w56,w113],[w0,w1,w2,w20,w56,w113,w451],[w232,w0,w1,w2,w20,w56,w113],[w452,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w109,w20,w56,w113],[w0,w1,w2,w20,w56,w307,w113],[w110,w0,w1,w2,w20,w56,w113],[w145,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w167,w20,w56,w113],[w0,w1,w2,w20,w56,w113,w165],[w224,w0,w1,w2,w20,w56,w113],[w161,w0,w1,w2,w20,w56,w113],[w0,w1,w2,w20,w173,w56,w113],[w0,w1,w2,w20,w56,w113,w453],[w354,w0,w1,w2,w20,w56,w113],[w308,w0,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 289) (nx := stop_x_8) (decHints stop_P 3481 [0xfe8f82f91f72fe1f,0xff8f0e0ca3ff5f92,0x6fe3fd3fc3fb3f06,0x14f09ff1f04ff3f2,0xf19f24f46fa2f36f,0x9f54f44f34f56f29,0x84f74f64f76f66f3,0xfd2f94fc2f61fb2f,0x4fa4f86f49ff2fe2,0xe4fd4fa6fc4f03fb,0xc2b22f12f23f13f,0x92b2b0c2b760df2b,0xdf30e2b6b2b2b1e,0x1b35b88304f23276,0xf4f3e2b0b2b2b1b3,0x2b2b42b201df0e2b,0xb8bf42b2b52bb6f5,0x2b92b1b0e2b4b0e2,0x2e2b1b9e933f992e,0x2b1b2b2b6b2e2b6b,0xb85b1e1b5b885b0e,0x2b0b0b2b93b3b985,0xf3e30b0c0e0b0c0b,0xb0b2b92b1e31e8f1,0x3b3b93b93b92e2b0,0x2b0e0b3b93b93b89,0x2b0b2b0b2b0b2b0b,0xf0e0b05f0b0b2b0b,0x40b50b50b40e0b43,0xb0b4b0e0b801df0b,0xe859f1b1bc6f1e80,0xe0be60df0b0c0b1,0xe0b15f3e0b0e2b0c,0x40b50b50b40b25f0,0x1e953f0e0b4b0e0b,0xdf3e60df2b0e0b2b,0x9fe60df3e60dfe60,0xbe60df31b35b8830,0xb3e92b92b0b0b2b2,0xb0b2b0ba1f2b4e95,0xb2b0b0b2b0b5b2b0,0x5b885b0b63f2b0b0,0x85b85bd6f1b1b79f,0xb2b0c0e2b32b0c2b,0xb6b0e2b6b3e2b0b2,0xb0e2b42b52b52b42,0xe2b93b3b91b0e2b4,0xe2b1e31e814f2e31,0xb93b6b93b3b92b92,0x2b3b3b93b1b93b93,0x90c91e81e1b1e89e,0xb36b33e90c9d30df,0x88336f030d30df36,0xb92b1e93c33c33c,0xf599493b992b90b9,0x94b0e9e6f4995989,0x3fae971f3e9f6f0e,0x3f8802e6b882e6b7,0xe3b986835f60608,0xb0c3b0c3ba2f7e39,0x1e845f3b33b0c0e3,0x993b3b93b33f91e3,0x893b3b92e3b9971f,0x32f3b93f93b3b93b,0x7f3b2b3b6b99f6b,0x7f3b0b3b2b3b0b3b,0xe96b65f6b55f1e81,0x57f47f37f27f1e80,0xbf3b43b53b53b43b,0xc91e83b3b4b0e3b9,0xc0c1e9a9f51f990,0x992b90b90b92b1e9,0x94b0e9495959493b,0x6b30e951f99b9f0e,0x6f51f351f51f36b3,0xe951f351f32c8834,0xe985f9975f3e96b2,0xe6b882e6b0e995f2,0xfabfd9f67f88c9f2,0xc3b8bbf8e9f87f77,0x2b1e3b0c0e3b33b0,0xb0e92b3b0b3b0b3b,0xb0e3b43b53b53b43,0xe393b3b9cbf0e3b4,0x3b93b91e31e824f6,0xb93b975f993b3b99,0xb6b03b3b93bc7f93,0x1e86b66b8b1e86b8,0x40c4840c41e86060,0x880df15b15b11e94,0xe419f880df1880df,0x544880df1880df11,0xe480e42b0e40b0e4,0x945e980e44b3e480,0xe41e5b1e91e4dbf4,0xf9f631df1e41e5b1,0x193b3b91e40afd7f,0xc0e50c5455429f6e,0x93b5b93b3b92e150,0xdbf4943b85f93b3b,0x3b3b93bebf92e455,0xb40e545bfbf5b1af,0xcf50b2e50cf52b56,0x40e545b2af5be7f1,0xf2cf2e5241df5a5f,0xe53cff7f541df3a,0x41df4cf1e5454af4,0x150c0e55cf4b1e5a,0xe50b0e50e40c0e5,0x1df0e5c41df0e52b,0x9e41df0e54b3e5d4,0x91e1455456f6e11e,0x49455440e982e989,0x45545b6b5b6b82e9,0xf08f45545b6b5b6b,0x5454251df151df5a,0xe45440c0e4340c4,0x4351df0e42b0e40b,0x1df0e44b3e46cf0e,0x1331313193b3b955,0xb93b931311e434f3,0x93b9492e43b93b93,0x1e5b0e48441e5b3b,0x751df651df0e4844,0xdf90c982e48cf7cf,0xe9e90df1e90c9e90,0xdfe90df31b36b30,0x2c88344fe90df3e9,0x92b1e9e90df4b4b3,0xe99cf0e92b90b90b,0x9949595949b51df0,0xf99c7f2e91b2e93b,0x1b6b1b1e94b2e9eb,0x1b4b4b1b6b881b6b,0xf4b4b6afccf88acf,0x61df4b4b8af18f7a,0xe854f6e393b3b982,0xb0c0e3b0c3b1e4b1,0x5f93b3b93b93b933,0xb994b993b93b93b9,0x3b1e4b1e81e1b2e3,0xe80b3b2b3b0b3b2b,0x2e3b361df3b1e4b1,0x43b53b43b1e4bdcf,0xe90a0df90c1e953b,0xb90b90b92b1e90c0,0x9ecf0e9561df0e92,0xcf49959761df5994,0xf31b31b31e93b99f,0x4b788339f7370a0d,0xe1b4bae993f3e91e,0xb9af8861e4b1b882,0x3b0c3b1e4baaf2e4,0xb3b2b1e3b0c0e3b3,0x3b3b0b3bb61df0b3,0xd61df0e3bc61df2b,0x53b53b43bb5f0e3b,0x6f7e390e3b1e943b,0x93b1b934b4b31e86,0x93b3b93b73f93b3b,0x993b3b993b893b3b,0xb1b1e86b1b6b1b4b,0xf4b4b28f1e81b4b4,0x2b6b026b84b4b8ba,0xe2b0c2b340df2b0c,0x25b76f202340df03,0x92b3b0e2b1e1b5b0,0x6b32f6b2ba1f3e2b,0x2b1e1b5b6b1af5b0,0x42b52b52b42b0b2e,0x2b2b1b0e2b4b0e2b,0x2b271df6e2b171df,0x1e1b5b038f5b1b2e,0xb2b1e6b1b5b1b5b,0x160dfcb160df2b0e,0xc0b0c0b64f8bcb8b,0xb160df0b0c0e0b0,0xd1b1bcb1e5b471df,0x90b1e6b2b0b0b2bd,0x1b1b6b1e5b3b2e0b,0xb2b2b171df2b2b6b,0xb0b2b0b2b0b2b2e0,0x5b0e2b0b571df2b0,0x40b671df1b1b8b1e,0xbcaf0b40b50b50b,0xc2b1e5b0b0b4b0e,0x2b871df060df2b2b,0xe2b3b0e2b0c0c1e,0x52b52b42b0b2e2b9,0xb1b0e2b4b0e2b42b,0x60df2b2b6b60f26,0x60f2060df60f0e2b,0x1e1b5b60f25b74f2,0xf5b8b6b99f6b1e2b,0xdf3e2b1e1b5b6bfb,0xf5b0e2b1b3e2b971,0x1b5b1e1b5b8ba71d,0xb040df0b0c0b1b5b,0xb71df3b1e0b0c0e0,0x2b0e0bc71df91e0b,0xbd71df50b0b40b0e,0x1e0be71df40b0b50,0x81df1e0bf71df4b,0xb0b0b2b1e6b181df,0xb84f0cb0040dfcb2,0xb6b2b3c1b1bcb1e5,0xb6b1e5b1e6b2b0e0,0xb2b0b0b2b2b6b1b1,0xb2b0b5b2b971df2,0xb0b0b2b0b48f2b0b,0x8811e5b61b1b01e5,0x440c47a0df40c46b,0x7a0df10e2b5b2b2b,0x41b11b11e4b2f212,0x1df494381df43b0e,0xb86b2b5b1e2b4448,0xe454481b81b1e486,0xe4681df0e4581df0,0xb45b2e2b1b0e44b3,0x440e2b5b2b2b2e42,0xb2e41e1b0e4781df,0xf2e12b0b0b2b1e81,0x150c0e50c5455461,0xe541e82b0b0b2b2e,0xb2b1e83b2e595840,0x2b2e45542b40b2b0,0x881df545540b2b0b,0xf1b1ba81df58f2e5,0x81df554540e5b81d,0xe5150c0e54b0e5c,0xe50e490e53b0e50c,0xe54b3e55b0e55b0,0x4c2f2e11e2b1e85b,0x5541e81e2b1e1455,0x42b455441e2b1e84,0x41e1b5b40e541e2b,0x49a0df40c455455b,0x54490e43b0e40c0e,0xe81df0e4d81df0e4,0x881f81df0e44b3e4,0x19a0df2b0e0b2b6b,0x9a0df19a0df9a0df,0xb9a0df11b11e494f,0x486b86b2b0e0b6b2,0xdf2b81b86b0e46b4,0x2b2e40b0b2b0b271,0xb091df2b0b0b2b4,0x91df1b1b191df1e4,0xc2b6b60f26b1e42,0xf1e2b0c2b0b0df2b,0xb0df60f0e2b0b0d,0x5b60f25bd2f260f2,0x2b3b0e2b1b4b4b1b,0x5b8b6b55f6b3e2b9,0xb1b4b4b1b5b6be7f,0x91df0e2b391df3e2,0xb2b42b52b52b42b4,0x4b3e2b48f2e2b0b2,0xb1b5b8b68f5b1e2b,0x4b5b691df1b4b1b4,0x2b0b0b2b1e6b1b4b,0x5be2f77b71b0df7b,0xc0e0b0c0b1e4b1e,0xb0e0b1b2b1b0df0b,0x90b1e4b1e5b1e6b2,0xf0b3b2e0b791df0b,0xb1b2b0b0b2b891d,0x2b2b0b0b2b0b5b2b,0x4b1e5b2e0b2b2b4b,0x1df2e0b991df0b1e,0xb91df0b40b1e4ba9,0xc91df0b50b40b50b,0xe2b6b0df2b0c1e2b,0x2b90e2b3b0e2b0c0,0xe91df0e2bd91df3e,0x2b2b42b52b52b42b,0xf7b1e2b6b7b26b0b,0x7b25bf2f27b26b0d,0xb2b63f1e2b1e4b5b,0x5b6b2af5b66b65f6,0xe2b571df2b2b1e4b,0xaf5b4b3e2b091df5,0xb1e4b78f2e4b5b6d,0xe0b0c0e0b1b0b0c0,0xb1b3e0b90e0b3b0,0x40b50b50b40b1b0e,0x2b0e0b2b1e6b0e2b,0xfdbcbdb7b0dfcb1b,0x2b1b4b4b1b1e5b49,0x1b1e5b1e6b2b0b0b,0xb2b0b1b2b1b4b4b,0xb2b2b0b2b0b2b0b,0x4b1b1e5b4b2b2b0b,0xc8815b4b4b5b1b4b,0x540df40c45b15b13,0x6f010540df1440c4,0x85b85b3c13c11e48,0xdf4941a1df43b0e4,0xcf1e48c9f80442a1,0x5b442b40b0e4868a,0xb3e45441e5b1e41e,0x2e4eaf43a1df0e44,0x11e85a1df2e46060,0xc50c5140e54a4f6e,0xe16a1df5150c0e50,0xb2e595840e545e81,0x5ba71df5b38f1e83,0xdf52b540e5781df4,0x8f8a1df50b2e57a1,0x4554eaf45bdaf5b6,0xfba1dffaf9a1df2e,0xdf55c5f45540e552,0x5150c0e54b0e5ea1,0xe590e53b0e50c0e,0x54b3e50e42b0e50b,0xb4f6e11e8fa1df0e,0xe845545e81e14554,0x5b8b45545b8b5b01,0x6040b1df455445b6,0x40c455451b1df460,0xc0c1e42b1dfd5f4,0xe40b0e490e43b0e4,0xdf0e44b3e45442b0,0xf15b15b1cc8813b1,0x5f4403fd5f1d5fd5,0xb85bd5f1d5f10e4d,0x4a5f44867f883f85,0xe41e5b89af8ccf0e,0xb1df2e41e5b45b1,0xb1df88f0bf4b1df4,0xc03c00e48b1df447,0x40df00c01b03c1b3,0xd40df0d40df00c0d,0xb4b03c03c0c4f0e0,0xf901b79fc6f1b3c4,0xbb1dfab1df3b9b1d,0xb0eb1df98f9cb1df,0xaf631df0d9f27f03,0x4b4b6af651df08f3,0xfb1df0b8b2b1b28f,0xdf1c1df2b1b0c1df,0xf1b01b8b1b0b02c1,0xb4b1b191df1ba81d,0xc1dfa8f400e4b1b4,0xdf6c1df505c1df54,0xf0e5f62f6b8f47c1,0xbc8f4b4b1df09a1d,0x4b4bbc1df62f60e4,0xb1e1b77b77bcc1df,0x77ba6f77b7660df7,0xc4b660df2e4b77b,0x60df4b0c0e4b0c4b,0x37f61e1bdc1df4b6,0xf5af541dff9f6abf,0xec1df4b92e4b751d,0x1df4b3b4b94b3b4b,0x2b2e4b1b4b5e1bfc,0xb2b4b0b4b0d1df4b,0xf6faf61d1df4b0b4,0x4be5f3e4bc8f4b0b,0x4b44b54b1bf4b43e,0x4b0c1e4b3d1df4b5,0x4b94b0c0e4b640df,0xb4b2b4b94b3b4b3b,0xdf4b4b2b4b0b4b0,0x4b44b54b54b44bd4,0xdf7b1e1b77b77b0e,0x77b77bd4f77b7640,0x77f47f01e1b1e4b,0x4b7cf151dff7fd7f,0xba1df01e4b5e1b1e,0x62e4b2bf2e4b88f0,0x6d1dfe5f5d1df60c,0xd1df0c0ce5f6e5f6,0x1b963b8d1df3b697,0x2b1b0b9d1df0b62b,0xd1df564ad1df0e4b,0xcd6d40df62f6465b,0xe6e5f61b6cd1bcd6,0xe5f4b6cd6cd6e4f0,0x1bd6f59f1be5f64b,0xdf3cf0af687f57f6,0xbaf4b4b7af8cf251,0x81df1b61b671df1b,0xb691df1b291df1bb,0x1df652f61b78f4b4,0xf4b2bf0e4b62f67b,0x881dd1df4b4bcd1d,0xdf5c0df15b15b1cc,0x40c413f5c0df15c0,0x5c0df1e40c45c0df,0x85b5c0df4b4b10e4,0x3b0e48e9f835f85b,0xaf18f0e44af1e494,0xe41e5b8aaf4b4b8,0xb4b5b45b3e42b40b,0xd1df4ed1df0e45b4,0xbbc1df41b1df3e4f,0x4b4452e4cd1df4b4,0x455423f6e11e81e4,0xe8150c0e50c51e4b,0x3b2e5951e4b45545,0x1e4b45545b1b5b1b,0x1df40e540b2e52b5,0xf2e50e1df51e4b8b,0x1e42e5444b441e1d,0x1e40c0e47c0df40c,0x3e1df91e42e1df3b,0x1df0e42b0e40b0e4,0x8152e45e1df0e44e,0x177c0df15b15b178,0x5b85b1e4b1e412f7,0x61df4b1e48bbf868,0x1e4b1e41e5b1e4b2,0xb3e41e4b0e4c5f44,0x3b0e50c0e5150c54,0xe56e1df0b1e590e5,0x8e1df0e57e1df2b1,0xe80e40e59e1df0e5,0x4b1140e5422f6e11,0xb4b8840e545e814b,0xe51b45b1b5b1b84,0x55a1df45b4b4b1b4,0xd1df4b4bcc1df40e,0x4b445544d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 41 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w20,w56,w113]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 41) (nx := stop_x_9) (decHints stop_P 45 [0x1f72f5e0ce1fae0c,0xa3ff5f92fe8f82f9,0xfd3fc3fb3f06ff8f,0x9ff1f04ff3f26fe3,0x24f46fa2f36f14f0,0xf44f34f56f29f19f,0x4f64f76f66f39f54,0x94fc2f61fb2f84f7,0xd2f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xaaf3aaccfa00ea00
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 34) (p1 := 50) (p2 := 54) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128893__k13

theorem PEqualNP.Outside.V_meta_128893__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318377203132852736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318377203132852736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128893__k13.upper, PEqualNP.Outside.V_meta_128893__k13.lower⟩
