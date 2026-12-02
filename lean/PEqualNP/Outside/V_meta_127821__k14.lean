import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127821__k14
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
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xcccccccccccccccc
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xff00ff00ff00ff00
def Jd : Nat := 0xaaaaaaaaaaaaaaaa
def Je : Nat := 0xffffffff00000000
def Jf : Nat := 0xffff0000ffff0000
def Jg : Nat := 0xfffffffff0f0f0f0
def Jh : Nat := 0xffffffffcccccccc
def Ji : Nat := 0xfff0fff0fff0fff0
def Jj : Nat := 0xaa00aa00aa00aa00
def Jk : Nat := 0x0000ff000000ff00
def Jl : Nat := 0x0000aaaa0000aaaa
def Jm : Nat := 0xa0a0a0a0a0a0a0a0
def Jn : Nat := 0x2222222222222222
def Jo : Nat := 0x0f0f0f0f0c0c0c0c
def Jp : Nat := 0x0000aa000000aa00
def Jq : Nat := 0xfcfcfcfcfcfcfcfc
def Jr : Nat := 0xfaf0faf0faf0faf0
def Js : Nat := 0xcccc0000cccc0000
def Jt : Nat := 2863311530
def Ju : Nat := 0x3333000033330000
def Jv : Nat := 0xaaaaaaaa88888888
def Jw : Nat := 0xfffffffffcfcfcfc
def Jx : Nat := 0x0f000f000f000f00
def Jy : Nat := 0xeecceecceecceecc
def Jz : Nat := 0xfafafafafafafafa
def JA : Nat := 0xaaa0aaa0aaa0aaa0
def JB : Nat := 0xaaaaaaaaa0a0a0a0
def JC : Nat := 0x00cc00cc00cc00cc
def JD : Nat := 0xaaaa00aaaaaa00aa
def JE : Nat := 0x0000ffff0000f0f0
def JF : Nat := 0xfff0fff0ccc0ccc0
def JG : Nat := 0x0000ffff0000cccc
def JH : Nat := 0x0a0a0a0a0a0a0a0a
def JI : Nat := 0xffff00ffcccc00cc
def JJ : Nat := 0xaaaaaaaaaa00aa00
def JK : Nat := 4278255360
def JL : Nat := 0xff00ff00cc00cc00
def JM : Nat := 0xffccffccffccffcc
def JN : Nat := 0x00aa00aa00aa00aa
def JO : Nat := 0x0c0c0c0c0c0c0c0c
def JP : Nat := 0xcc00cc00cc00cc00
def JQ : Nat := 0x00ff00ff00cc00cc
def JR : Nat := 0x0f0f00000f0f0000
def JS : Nat := 0x8888888888888888
def JT : Nat := 0x3300330033003300
def JU : Nat := 0x3333333330303030
def JV : Nat := 0xffffccccffffcccc
def JW : Nat := 0xffff55ffcccc44cc
def JX : Nat := 0x55ff55ff44cc44cc
def JY : Nat := 0xeeeceeeceeeceeec
def JZ : Nat := 0xf0f00000f0f00000
def J0 : Nat := 0xfcfc0000fcfc0000
def J1 : Nat := 0xa8a8a8a8a8a8a8a8
def J2 : Nat := 0xf0f0f0f0fff0fff0
def J3 : Nat := 572662306
def J4 : Nat := 0xffff00fff0f000f0
def J5 : Nat := 3435973836
def J6 : Nat := 0x00ff000000ff0000
def J7 : Nat := 0xffffffff00cc00cc
def J8 : Nat := 0xaa22aa22aa22aa22
def J9 : Nat := 0xaa88aa88aa88aa88
def Ka : Nat := 0xcfcfcccccfcfcccc
def Kb : Nat := 0xeeeeeeeeecececec
def Kc : Nat := 0xf3f0f3f0f3f0f3f0
def Kd : Nat := 0xfcf0fcf0fcf0fcf0
def Ke : Nat := 0xffffffff0c0c0c0c
def Kf : Nat := 0xffffffff44cc44cc
def Kg : Nat := 0x44cc44cc44cc44cc
def Kh : Nat := 0xb3b3a0a0b3b3a0a0
def Ki : Nat := 0x00a000a000a000a0
def Kj : Nat := 0xf000f000f000f000
def Kk : Nat := 0x3030303030303030
def Kl : Nat := 0xff330000ff330000
def Km : Nat := 0xffffffffaa00aa00
def Kn : Nat := 0xffffffffcccc00cc
def Ko : Nat := 0x0000aa002222aa22
def Kp : Nat := 0x0000ffcc0000ffcc
def Kq : Nat := 0x5050505050505050
def Kr : Nat := 0xeeeeeeeecccccccc
def Ks : Nat := 168430090
def Kt : Nat := 0xeeeeeeeeeecceecc
def Ku : Nat := 0xfcfcf0f0fcfcf0f0
def Kv : Nat := 0xfff0fff0fcf0fcf0
def Kw : Nat := 0xfffff0f0fffff0f0
def Kx : Nat := 0x8888aaaa8888aaaa
def Ky : Nat := 0xaaaaaaaa00000000
def Kz : Nat := 0xecececececececec
def KA : Nat := 0xf8f8f8f8f8f8f8f8
def KB : Nat := 202116108
def KC : Nat := 0x0000aaa00000aaa0
def KD : Nat := 0x0000ff000000cc00
def KE : Nat := 0x00f000f000f000f0
def KF : Nat := 0xf0f0f0f0f2f2f2f2
def KG : Nat := 0xffffffff88888888
def KH : Nat := 4210096880
def KI : Nat := 0x0000aaaa0000aa00
def KJ : Nat := 0x3230323032303230
def KK : Nat := 0x8888000088880000
def KL : Nat := 0xaaaaaaaa00880088
def KM : Nat := 0xf2f0f2f0f2f0f2f0
def KN : Nat := 0xffffffffff00ff00
def KO : Nat := 0x0000aaaa0000a0a0
def KP : Nat := 0x5555000055550000
def KQ : Nat := 0xcececececececece
def KR : Nat := 0xdcdcdcdcdcdcdcdc
def KS : Nat := 0xff00ff00f000f000
def KT : Nat := 0xffff00aaffff00aa
def KU : Nat := 251662080
def KV : Nat := 0x0000cccc0000cccc
def KW : Nat := 0x0000faf00000faf0
def KX : Nat := 0x0303000003030000
def KY : Nat := 0xaaaaaaaaa2a2a2a2
def KZ : Nat := 0xf030f030f030f030
def K0 : Nat := 0xf0f0fff0f0f0fff0
def K1 : Nat := 0xf3f3f0f0f3f3f0f0
def K2 : Nat := 0xfafafafafaf0faf0
def K3 : Nat := 0xfc00fc00fc00fc00
def K4 : Nat := 0xff33ff00ff33ff00
def K5 : Nat := 0xffffa0a0ffffa0a0
def K6 : Nat := 0xffffffffcc00cc00
def K7 : Nat := 0xfffffffffaf0faf0
def K8 : Nat := 4244438268
def K9 : Nat := 4293984240
def Qa : Nat := 0x0202020202020202
def Qb : Nat := 0x2222aa222222aa22
def Qc : Nat := 0xaaaaaaaa00aa00aa
def Qd : Nat := 0xfefcfefcfefcfefc
def Qe : Nat := 0xff5f0000ff5f0000
def Qf : Nat := 0xffffff00ffffff00
def Qg : Nat := 0xffffffff0000ff00
def Qh : Nat := 0xfffffffff4fcf4fc
def Qi : Nat := 855651072
def Qj : Nat := 4092654576
def Qk : Nat := 0x0000ff000000f000
def Ql : Nat := 0x0000fff00000fff0
def Qm : Nat := 0x00ff00f000ff00f0
def Qn : Nat := 0x00ff00ff00f000f0
def Qo : Nat := 0x0f0c0f0c0f0c0f0c
def Qp : Nat := 0x0f0f0f0f000c000c
def Qq : Nat := 0x3333303033333030
def Qr : Nat := 0xaaaa0000aaaa2222
def Qs : Nat := 0xaaaaaaaa08080808
def Qt : Nat := 0xaaaaaaaa22222222
def Qu : Nat := 0xaaaaaaaaaaa0aaa0
def Qv : Nat := 0xcccc00cccccc00cc
def Qw : Nat := 0xccccccccffccffcc
def Qx : Nat := 0xccccffccccccffcc
def Qy : Nat := 0xcfcf0000cfcf0000
def Qz : Nat := 0xeeeeaaaaeeeeaaaa
def QA : Nat := 0xf0fcf0fcf0fcf0fc
def QB : Nat := 0xf0fff0fff0fcf0fc
def QC : Nat := 0xf2f2f2f2f2f2f2f2
def QD : Nat := 0xfcfcccccfcfccccc
def QE : Nat := 0xffff00fffcfc00fc
def QF : Nat := 0xffff00ffffff00cc
def QG : Nat := 0xfffffffffff0fff0
def QH : Nat := 2854398498
def QI : Nat := 4008505068
def QJ : Nat := 0x0000aaaa00008888
def QK : Nat := 0x0000ffff0000fcfc
def QL : Nat := 0x00fc00fc00fc00fc
def QN : Nat := 0x0f000f000c000c00
def QO : Nat := 0x22aa22aa22aa22aa
def QP : Nat := 0x3030303033303330
def QQ : Nat := 0x3330333033303330
def QR : Nat := 0x4c4c4c4c4c4c4c4c
def QS : Nat := 0x5500550055005500
def QT : Nat := 0x555f555f444c444c
def QU : Nat := 0x55ff55ff54fc54fc
def QV : Nat := 0x7777000077770000
def QW : Nat := 0x88aa88aa88aa88aa
def QX : Nat := 0xa2a2a2a2a2a2a2a2
def QY : Nat := 0xaa00aa0088008800
def QZ : Nat := 0xaaaa0000aaaa0a0a
def Q0 : Nat := 0xaaaa00aa88880088
def Q1 : Nat := 0xc0c0c0c0c0c0c0c0
def Q2 : Nat := 0xcc4ccc4ccc4ccc4c
def Q3 : Nat := 0xccccccccc0c0c0c0
def Q4 : Nat := 0xcceecceecceeccee
def Q5 : Nat := 0xeeee44eecccc44cc
def Q6 : Nat := 0xf000f000f300f300
def Q7 : Nat := 0xf8f80000f8f80000
def Q8 : Nat := 0xfafa0000fafa0000
def Q9 : Nat := 0xff000000ff000f00
def Va : Nat := 0xff00ff00fc00fc00
def Vb : Nat := 0xffaaffaaffaaffaa
def Vc : Nat := 0xffff0000ffff2222
def Vd : Nat := 0xffff00ccffff00cc
def Ve : Nat := 0xffffaa88ffffaa88
def Vf : Nat := 0xffffffff33003300
def Vg : Nat := 0xffffffffeecceecc
def Vh : Nat := 0xfffffffff0fcf0fc
def Vi : Nat := 0xffffffffffccffcc
def Vj : Nat := 4076008178
def Vk : Nat := 4291624908
def Vl : Nat := 0x0000fff00000ccc0
def Vm : Nat := 0x0000ffff0000ff00
def Vn : Nat := 0x00ff00ff000c000c
def Vo : Nat := 0x00ff00ff33cc33cc
def Vp : Nat := 0x0e0e0a0a0e0e0a0a
def Vq : Nat := 0x2200220022002200
def Vr : Nat := 0x2220222022202220
def Vs : Nat := 0x2222222222002200
def Vt : Nat := 0x3030000030300000
def Vu : Nat := 0x4444000044440000
def Vv : Nat := 0x4444444444444444
def Vw : Nat := 0x5f5f00005f5f0000
def Vx : Nat := 0x8c8c8c8c8c8c8c8c
def Vy : Nat := 0xaaa0aaa088808880
def Vz : Nat := 0xaaaaaaaaaa88aa88
def VA : Nat := 0xcccccccccfcccfcc
def VB : Nat := 0xee00ee00ee00ee00
def VC : Nat := 0xeeeeeeeeeeeeeeee
def VD : Nat := 0xf030f000f030f000
def VE : Nat := 0xf0f0f0f0fcfcfcfc
def VF : Nat := 0xf8f8f0f0f8f8f0f0
def VG : Nat := 0xfafaf0fafafaf0fa
def VH : Nat := 0xff000000ff003300
def VI : Nat := 0xff0cff0cff0cff0c
def VJ : Nat := 0xffff0000ffff0a0a
def VK : Nat := 0xffff55fff0f050f0
def VL : Nat := 0xfffffffffcf0fcf0
def VM : Nat := 2852170240
def VN : Nat := 2862656160
def VO : Nat := 0x0000fafa0000faf0
def VP : Nat := 0x000f000f000c000c
def VQ : Nat := 0x00aa00aa22aa22aa
def VR : Nat := 0x0300030003000300
def VS : Nat := 0x0a000a000a000a00
def VT : Nat := 0x0a0a0a0a08080808
def VU : Nat := 0x0c0c00000c0c0000
def VV : Nat := 0x0f0f0f0f040c040c
def VW : Nat := 0x2222002222220022
def VX : Nat := 0x2222aaaa2222aaaa
def VY : Nat := 0x30f030f030f030f0
def VZ : Nat := 0x444c444c444c444c
def V0 : Nat := 0x5577000055770000
def V1 : Nat := 0x55ff55ff50f050f0
def V2 : Nat := 0x5757000057570000
def V3 : Nat := 0x8888cccc8888cccc
def V4 : Nat := 0xa0a0a0a0a2a2a2a2
def V5 : Nat := 0xa0a0a0a0aaa0aaa0
def V6 : Nat := 0xa0a0aaaaa0a0aaaa
def V7 : Nat := 0xa2a0a2a0a2a0a2a0
def V8 : Nat := 0xaa00aa00aa22aa22
def V9 : Nat := 0xaa00aa00ae0cae0c
def Xa : Nat := 0xaaa8aaa8aaa8aaa8
def Xb : Nat := 0xaaeeaaeeaaeeaaee
def Xc : Nat := 0xbafabafabafabafa
def Xd : Nat := 0xc8c0c8c0c8c0c8c0
def Xe : Nat := 0xc8c8c8c8c8c8c8c8
def Xf : Nat := 0xcc00cccccc00cccc
def Xg : Nat := 0xccccccccfefcfefc
def Xh : Nat := 0xdfdfccccdfdfcccc
def Xi : Nat := 0xecec0000ecec0000
def Xj : Nat := 0xeeec444ceeec444c
def Xk : Nat := 0xf0f0f0f0f3f0f3f0
def Xl : Nat := 0xf0f0f0f0faf2faf2
def Xm : Nat := 0xf300f300f300f300
def Xn : Nat := 0xf4f4f0f0f4f4f0f0
def Xo : Nat := 0xf4fcf4fcf4fcf4fc
def Xp : Nat := 0xf500f500f500f500
def Xq : Nat := 0xf5f5f0f0f5f5f0f0
def Xr : Nat := 0xff0f0000ff0f0000
def Xs : Nat := 0xffcc0000ffcc0000
def Xt : Nat := 0xfffcfffcfffcfffc
def Xu : Nat := 0xffff00ffffff00f0
def Xv : Nat := 0xffff555fcccc444c
def Xw : Nat := 0xffffffff00aa00aa
def Xx : Nat := 0xffffffff0a0a0a0a
def Xy : Nat := 0xffffffff22222222
def Xz : Nat := 0xffffffff444c444c
def XA : Nat := 2863268010
def XB : Nat := 0x0000aa220000aa22
def XC : Nat := 0x0000eeec0000eeec
def XD : Nat := 0x0000eeee0000eecc
def XE : Nat := 0x0000fafa0000fafa
def XF : Nat := 0x0000fcfc0000fcfc
def XG : Nat := 0x0000ff002222ff22
def XH : Nat := 0x0000ffff0000ffcc
def XI : Nat := 0x0022002200220022
def XJ : Nat := 0x0088aaaa0088aaaa
def XK : Nat := 0x00a0aaaa00a0aaaa
def XL : Nat := 0x00aaaaaa00aaa0aa
def XM : Nat := 0x00cc000000cc0000
def XN : Nat := 0x00cf00cc00cf00cc
def XO : Nat := 0x00ee00ee00cc00cc
def XP : Nat := 0x00fa00fa00fa00fa
def XQ : Nat := 0x00fc000000fc0000
def XR : Nat := 0x040c040c040c040c
def XS : Nat := 0x0707000007070000
def XT : Nat := 0x0a020a020a020a02
def XU : Nat := 0x0a0a000a0a0a000a
def XV : Nat := 0x0a0a0a0a000a000a
def XW : Nat := 0x0a0a0a0a0a000a00
def XX : Nat := 0x0c0e0c0e0c0e0c0e
def XY : Nat := 0x0e0e0e0e0c0c0c0c
def XZ : Nat := 0x0e0e0e0e0e0c0e0c
def X0 : Nat := 0x0f0300000f030000
def X1 : Nat := 0x0f0f050f0c0c040c
def X2 : Nat := 0x0f0f0f0f000a000a
def X3 : Nat := 0x0f0f0f0f0f000f00
def X4 : Nat := 0x0f0f0f0f0f0c0f0c
def X5 : Nat := 0x0fcf00000fcf0000
def X6 : Nat := 0x0fcf00cc0fcf00cc
def X7 : Nat := 0x3232323232323232
def X8 : Nat := 0x3333202033332020
def X9 : Nat := 0x3333330033333300
def Ya : Nat := 0x3333333332303230
def Yb : Nat := 0x3333333333003300
def Yc : Nat := 0x33f300f033f300f0
def Yd : Nat := 0x4444444444cc44cc
def Ye : Nat := 0x444444444c4c4c4c
def Yf : Nat := 0x54fc54fc54fc54fc
def Yg : Nat := 0x5550555055505550
def Yh : Nat := 0x5555ff554444cc44
def Yi : Nat := 0x5555ff555050f050
def Yj : Nat := 0x55ff55ff040c040c
def Yk : Nat := 0x7070505070705050
def Yl : Nat := 0x7700770077007700
def Ym : Nat := 0x8080a0a08080a0a0
def Yn : Nat := 0xa0a0ececa0a0ecec
def Yo : Nat := 0xa0aaa0aaa0aaa0aa
def Yp : Nat := 0xaaa0aaa0aaa2aaa2
def Yq : Nat := 0xaaaa0000aaaa0000
def Yr : Nat := 0xaaaa000aaaaa000a
def Ys : Nat := 0xaaaaaaaa000a000a
def Yt : Nat := 0xaaaaaaaa02020202
def Yu : Nat := 0xaaaaaaaa0a000a00
def Yv : Nat := 0xaaaaaaaa22002200
def Yw : Nat := 0xaaaaaaaa88008800
def Yx : Nat := 0xaaaaaaaaa0aaa0aa
def Yy : Nat := 0xaaaaaaaaa8a8a8a8
def Yz : Nat := 0xaaeeaaeea0eca0ec
def YA : Nat := 0xaeaeaeaeae0cae0c
def YB : Nat := 0xafaaafaaafaaafaa
def YC : Nat := 0xbabababababababa
def YD : Nat := 0xc0c0f0f0c0c0f0f0
def YE : Nat := 0xcc00cc00cf00cf00
def YF : Nat := 0xcc440000cc440000
def YG : Nat := 0xcc44cc44cc44cc44
def YH : Nat := 0xccc0ccc0ccc0ccc0
def YI : Nat := 0xccccc0c0ccccc0c0
def YJ : Nat := 0xcccccccc00cc00cc
def YK : Nat := 0xcecccecccecccecc
def YL : Nat := 0xcfcccfcccfcccfcc
def YM : Nat := 0xdc00dc00dc00dc00
def YN : Nat := 0xdc50dc50dc50dc50
def YO : Nat := 0xdd00dd00dd00dd00
def YP : Nat := 0xeee0eee0ccc0ccc0
def YQ : Nat := 0xeeee4444eecc44cc
def YR : Nat := 0xeeeecceeeeeeccee
def YS : Nat := 0xf0f0f0f0faf0faf0
def YT : Nat := 0xf0f0fcfcf0f0fcfc
def YU : Nat := 0xf0faf0faf0faf0fa
def YV : Nat := 0xf0fff0ffc0ccc0cc
def YW : Nat := 0xf2f2f2f2f2f0f2f0
def YX : Nat := 0xf2f2fafaf2f2fafa
def YY : Nat := 0xf5f50000f5f50000
def YZ : Nat := 0xf7f0f7f0f7f0f7f0
def Y0 : Nat := 0xfa00fa00fa00fa00
def Y1 : Nat := 0xfaf0faf0c8c0c8c0
def Y2 : Nat := 0xfafafafaf0f8f0f8
def Y3 : Nat := 0xfafafafaf8f8f8f8
def Y4 : Nat := 0xfcfcf0fcfcfcf0fc
def Y5 : Nat := 0xfdf0fdf0fdf0fdf0
def Y6 : Nat := 0xff00ff00f300f300
def Y7 : Nat := 0xff00ffccff00ffcc
def Y8 : Nat := 0xff0aff0aff0aff0a
def Y9 : Nat := 0xff0fff0fff0cff0c
def Za : Nat := 0xff550000ff550000
def Zb : Nat := 0xff55ff55cc44cc44
def Zc : Nat := 0xffccf0c0ffccf0c0
def Zd : Nat := 0xffccff00ffccff00
def Ze : Nat := 0xffccffccfcccfccc
def Zf : Nat := 0xffdcffdcffdcffdc
def Zg : Nat := 0xfff0fff044c044c0
def Zh : Nat := 0xfff0fff0ddd0ddd0
def Zi : Nat := 0xffff0000ffff0c0c
def Zj : Nat := 0xffff0000ffff3300
def Zk : Nat := 0xffff000fcccc000c
def Zl : Nat := 0xffff00aacccc0088
def Zm : Nat := 0xffff00fcffff00fc
def Zn : Nat := 0xffff00ffcccc0ccc
def Zo : Nat := 0xffff55fffcfc54fc
def Zp : Nat := 0xffff55ffffff44cc
def Zq : Nat := 0xffffa8a8ffffa8a8
def Zr : Nat := 0xffffccfffcfcccfc
def Zs : Nat := 0xfffff5fffcfcf4fc
def Zt : Nat := 0xffffffff0f000f00
def Zu : Nat := 0xffffffffaaa0aaa0
def Zv : Nat := 0xffffffffaaaa00aa
def Zw : Nat := 0xffffffffccccffcc
def Zx : Nat := 0xfffffffff8f8f8f8
def Zy : Nat := 0xfffffffffc00fc00
def Zz : Nat := 0xfffffffffcfcf0fc

def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x9e9e9e9e9e9e9e9e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (240,3,[0,1],true) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(51,3,[0,2],false),(85,3,[1,2],false),(240,3,[0,1],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,s1_s_2,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,128]
def s1_QM : List Nat := [1,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 7 5 3 8 (ofL [4681]) (ofL [32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3,4,5,6,7,8,9,10]]
def s1_d_2 : List (List Nat) := [[Kk,Kq,VC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 3 [19]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[0x1010101010101010,Jd,Ja,Jb],[Kk,Kq,Jd,Ja],[Kk,Jd,VC,Jb],[Kq,Ja,VC,Jb],[Jd,YC,Ja,Jb],[Jd,Ja,KR,Jb],[Jd,Ja,0xe0e0e0e0e0e0e0e0,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 1) (nx := s1_x_2) (decHints s1_P 10 [13156626724]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Kk,Jd,Ja,Jb],[Kq,Jd,Ja,Jb],[Jd,Ja,VC,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 27 [0x623810140510372a,0x0000030951621240]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 3 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[Jd,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 3) (nx := s1_x_4) (decHints s1_P 10 [206494111014]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 1 = s1_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 0xabdeabdeabdeabde
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,6,[0,3,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (51,3,[0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (1285,3,[1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_3 : SliceProp true s2_R s2_T (4369,3,[2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_4 : SliceProp true s2_R s2_T (12336,3,[0,3],true) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,6,[0,3,2],false),(51,3,[0,2],false),(1285,3,[1,3],false),(4369,3,[2,3],false),(12336,3,[0,3],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,s2_s_3,s2_s_4,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(4,[]),(0,[(1,0,1)]),(3,[]),(0,[]),(0,[(3,0,2)]),(0,[(3,0,2),(1,3,1)]),(0,[(3,1,2)]),(0,[(1,0,1),(3,3,2)])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,6,7,8,9,11,13,15],[0,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,64,128,256,512,2048,8192,32768]
def s2_QM : List Nat := [1,32,1024,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 10 10 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,4,3,11,12,10,13,15,6,8,14,16,19,7],[17,18,20,21,22,5,9,23,24,25,26,27]]
def s2_d_3 : List (List Nat) := [[0x2320232023202320,Jd,KR,Jc],[Jd,YM,Jb,Zf],[0xaafeaafeaafeaafe,KR,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [7]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[0x00dc00dc00dc00dc,Jd,KR,Jb,Jc],[0x2300230023002300,Jd,KR,Jb,Jc],[Yg,Ja,Jb,Jc,Vb],[Jd,YM,KR,Jb,Jc],[Jd,KR,Jb,Jc,Zf],[Jd,KR,Jc,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 19 [0x54b5020202bb0268,29186]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 6 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[0x0f0a0f0a0f0a0f0a,Jd,Ja,Jb,Jc,Vb],[Kq,Jd,Ja,Jc,Ji],[0x50f050f050f050f0,Jd,Ja,Jc],[Yg,Jd,Ja,Jb,Jc],[Jd,YB,Ja,Jb,Jc],[Jd,Ja,Jb,Xp],[Jd,Ja,Jb,Jc,Y8],[Jd,Ja,Jb,Jc,0xff50ff50ff50ff50],[Jd,Ja,Jb,Jc,0xffa0ffa0ffa0ffa0],[Jd,Ja,Jb,Jc,Vb,Ji],[Jd,Ja,Jb,Jc,Vb,0xfffafffafffafffa],[Jd,Ja,Jb,Y8],[Jd,Ja,Jr,Jc],[Jd,KQ,Jb,Jc],[Jd,KR,Jb,Jc],[Jd,Jy,Jb,Jc],[Jd,Jb,0xfcccfcccfcccfccc,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 6) (nx := s2_x_4) (decHints s2_P 51 [0x231020201920202b,0x304b031012120620,0x1b80a03120260260,1063255]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 17 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[JN,Jd,Ja,Jb,Jc],[KE,Jd,Ja,Jb,Jc],[JH,Jd,Ja,Jb,Jc],[Jx,Jd,Ja,Jb,Jc],[Kq,Jd,Ja,Jb,Jc],[QS,Jd,Ja,Jb,Jc],[Jm,Jd,Ja,Jb,Jc],[Jj,Jd,Ja,Jb,Jc],[Jd,Ja,Kj,Jb,Jc],[Jd,Ja,Jb,Jz,Jc],[Jd,Ja,Jb,Jc,Vb],[Jd,Ja,Jb,Jc,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 17) (nx := s2_x_5) (decHints s2_P 113 [0x0b0210b03104030c,0xb20918b2b04cb310,0x15b0dba010120201,0x01010101214150a0,0x9b04eb103016b031,0x20120b14fb101016,0xb013b04101042020,0x182013b052327027,2]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 12 = s2_d_6.length := rfl
def s2_d_7 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_7 : LevelN true s2_T 7 s2_d_7 := levelStep_fast (nl := 12) (nx := s2_x_6) (decHints s2_P 14 [0x77b5b1b63b2bab9b,140031673]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
def s2_x_7 := toC16 s2_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_7 : 1 = s2_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 8 := lowSearch s2_B s2_l_7 (by decide +kernel)

def s3_T : Nat := 0x8e8e8e8e8e8e8e8e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,128]
def s3_QM : List Nat := [1,16,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[Jd,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Jd,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x8efa8efa8efa8efa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (17476,3,[2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(65280,4,[0,1,2],false),(13107,3,[0,2,3],false),(17476,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,s5_s_2,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,9,10,11,15],[0,2,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,32768]
def s5_QM : List Nat := [1,4,256,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,5,3,4,10,7,8,14,6,9,11,12,13,15],[16,21,23,24,26,17,18,19,20,22,25,27,28,29,30,31],[32]]
def s5_d_2 : List (List Nat) := [[Jd,YN,Kj],[Xc,JP,Kj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[VY,Jd,JP,Kj],[Kq,Jd,JP,Kj],[QS,Ja,Kj,Jz],[0x7300730073007300,Jd,Jb,Jc],[Vx,Jb,Jz,Jc],[Jd,JP,Kj,Jz],[Jd,JP,Kj,Kd],[Jd,JP,Jb,Y0],[Jd,Ja,Kj,Kd],[Jd,YN,Jb,Jc],[Xc,JP,Jb,Jc],[Xc,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 5 [345171]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 12 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[0x0500050005000500,Jd,Ja,Jb,Jc],[Jx,Kq,Jd,Ja,Jc],[Jx,Jd,Ja,Kj,Jb],[Jx,Jd,Ja,Jz,Jc],[VY,Jd,JP,Jb,Jc],[VY,Jd,Ja,Jb,Jc],[0x3f003f003f003f00,Jd,Ja,Jb,Jc],[0x5000500050005000,Jd,Ja,Jb,Jc],[Kq,Vx,Jd,Jb,Jc],[Kq,Jd,JP,Jb,Jc],[Kq,Jd,Ja,Kj,Jc],[Kq,Ja,Jb,Jz,Jc],[QS,Jd,Ja,Kj,Jb],[QS,Ja,Jb,Jz,Jc],[Vx,Jd,Jb,Jc],[0xa0f0a0f0a0f0a0f0,Jd,Ja,Jb,Jc],[Jd,0xaf00af00af00af00,Ja,Jb,Jc],[Jd,YB,Ja,Jb,Jc],[Jd,JP,Ja,Kj,Jb],[Jd,JP,0xeeaaeeaaeeaaeeaa,Jb,Jc],[Jd,JP,Kj,Jb],[Jd,JP,Jb,Jz,Jc],[Jd,JP,Jb,Kd,Jc],[Jd,Ja,Kj,Jz,Jc],[Jd,Ja,Jb,Xm,Jc],[Jd,Ja,Jb,0xf5f0f5f0f5f0f5f0,Jc],[Jd,Ja,Jb,Y0,Jc],[Jd,Ja,Jb,0xfaaafaaafaaafaaa,Jc],[Jd,Ja,Jb,Kd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decHints s5_P 54 [0x202020942103b14b,0x7a23013750522b70,0x68140b581b020210,0x00001b160283100b]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 29 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[JO,Jd,Ja,Jb,Jc],[Jx,Jd,Ja,Jb,Jc],[JT,Jd,Jb,Jc],[Kq,Jd,Ja,Jb,Jc],[QS,Jd,Ja,Jb,Jc],[Jd,Q1,Ja,Jb,Jc],[Jd,JP,Ja,Jb,Jc],[Jd,JP,Jb,Jc],[Jd,Ja,Kj,Jb,Jc],[Jd,Ja,Jb,Jz,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 29) (nx := s5_x_4) (decHints s5_P 109 [0xdb020200c120205c,0xb09101035a312024,0x0153b2b90cb16ab1,0x02014b015bbb41c6,0x0202084c20200b12,0x212b8b02eb016b01,0x13b9b63c07b107fb,0x990337b16b02024b,0x00000412ca9b8b5b]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 10 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 17 [0x0160b40871a2b03b,332211]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 0x83ec83ec83ec83ec
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (43690,6,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(43690,6,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,8,9,15],[0,1,4,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,256,512,32768]
def s6_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_6 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 0xbefcbefcbefcbefc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (21760,3,[1,2],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(21760,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,15],[0,1,8,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s7_QM : List Nat := [1,2,256,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s7_d_3 : List (List Nat) := [[Jd,Q1,Jq,Jc],[Jd,Ja,0xcf00cf00cf00cf00,Jb],[Jd,Ja,Jb,Xm],[0xaeaeaeaeaeaeaeae,Ja,Jb,Jc],[YC,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 5 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[JO,Jd,Ja,Jb,Jc],[Kk,Jd,Ja,Jb,Jc],[Jd,Q1,Ja,Jb,Jc],[Jd,Ja,Jb,Jq,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 8 [2437446]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 6 [2114325]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x07fa07fa07fa07fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3084,3,[0,3],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (4369,3,[2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(3084,3,[0,3],false),(4369,3,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s8_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2]]
def s8_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 7 [1052690]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 0x0ac80ac80ac80ac8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_3 : List (List Nat) := [[JC,Jd,Jb,Jc],[JH,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 5 [131860]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 0x88b3dff888b3dff8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (2863311530,8,[1,2,4,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (16711935,7,[2,0,4,1],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (252645135,7,[0,3,1,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (65535,6,[1,2,3,0],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (168430090,6,[1,3,4],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (4042322160,5,[3,4,1,0],true) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (4026593280,3,[4,0,1],true) := mkSlice (w := 12) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (8738,3,[2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (655370,3,[1,4],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_13 : SliceProp true s10_R s10_T (16843009,3,[3,4],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_14 : SliceProp true s10_R s10_T (168427520,3,[1,3],true) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(2863311530,8,[1,2,4,3],false),(16711935,7,[2,0,4,1],false),(252645135,7,[0,3,1,4],false),(65535,6,[1,2,3,0],false),(858993459,6,[2,0,4,3],false),(168430090,6,[1,3,4],false),(4042322160,5,[3,4,1,0],true),(13369548,4,[0,2,4],false),(202116108,4,[0,3,4],false),(4026593280,3,[4,0,1],true),(4042260480,3,[3,1,0],true),(8738,3,[2,3],false),(655370,3,[1,4],false),(16843009,3,[3,4],false),(168427520,3,[1,3],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,s10_s_4,s10_s_5,s10_s_6,s10_s_7,s10_s_8,s10_s_9,s10_s_10,s10_s_11,s10_s_12,s10_s_13,s10_s_14,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(7,[]),(13,[]),(11,[]),(9,[]),(5,[]),(3,[]),(12,[]),(1,[]),(8,[]),(4,[]),(6,[]),(0,[(1,0,3)]),(0,[(1,1,2),(2,4,3)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(3,[(1,1,2)]),(1,[(1,0,2)]),(0,[]),(0,[(1,2,3)]),(0,[(2,2,3)]),(1,[(3,2,3)]),(1,[(0,1,3)]),(3,[(2,1,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(0,2,3)]),(0,[(1,0,3),(1,1,3)]),(0,[(1,0,3),(2,4,2)]),(2,[(3,1,3)]),(0,[(0,0,2)]),(0,[(2,0,3)]),(10,[]),(0,[(1,2,3),(2,4,0)]),(0,[(1,1,2),(2,4,0)]),(0,[(3,0,2),(1,4,3)]),(0,[(3,0,2),(1,4,1)]),(0,[(0,0,2),(1,4,3)]),(1,[(3,0,2)]),(1,[(1,0,2),(0,4,3)]),(0,[(1,0,3),(1,1,2),(0,4,5)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,1,3),(1,0,3),(1,1,2),(0,5,6)]),(0,[(1,0,3),(1,1,3),(1,1,2)]),(1,[(0,1,3),(1,4,2)]),(1,[(3,0,3)]),(0,[(2,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,14,15,16,17,20,21,23,27,31],[0,1,2,13,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,16384,32768,65536,131072,1048576,2097152,8388608,134217728,2147483648]
def s10_QM : List Nat := [1,2,4,8192,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 46 46 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,2,3,9,4,6,11,5,7,10,8,16,17,31,21],[28,46,51,12,47,48,53,57,25,44,49,50,54,56,74,22],[27,37,43,52,55,58,60,13,15,32,33,59,61,62,64,65],[71,72,73,93,96,97,98,14,20,23,26,30,35,38,40,42],[45,63,66,67,68,69,70,75,84,91,92,99,101,102,18,19],[24,29,34,36,39,41,76,77,78,79,80,81,82,83,85,86],[87,88,89,90,94,95,100,103]]
def s10_d_5 : List (List Nat) := [[Kp,V0,J9,Ja,Jb,Jc],[Kp,J9,Ja,Jb,Jc,Ve],[J6,J1,Ja,Jb,Jc,Zq],[0x3333220033332200,J9,Jb,Jc,Jf,Ve],[V2,J1,Ja,Jb,Jc,Qf],[V2,J1,Ja,Jc,Ji,Jf],[0x5757570057575700,J1,Ja,Jb,Jc,Jf],[J1,0xa8ffa8a8a8ffa8a8,Ja,Jb,Jc,Jf],[J9,Ja,Jb,Jc,Xs,Ve],[J9,Ja,0xf5f7f0f0f5f7f0f0,Jc,Jf],[Jd,Ja,Zc,Ji,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 12 [0x00a1f0301595256b]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 11 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[XF,Jd,Ja,Jc,Ji,Jf],[Kp,J9,Ja,Jb,Jc,Jf],[J6,J1,Ja,Jb,Jc,Jf],[Qm,Qq,Jd,Ja,Jb,Jc,Jf],[Qm,Jd,0xcc00cc0ccc00cc0c,Ja,Jb,Jc,Jf],[Qm,Jd,YI,Ja,Jb,Jc,Jf],[Qm,Jd,Ja,0xccffccfcccffccfc,Jb,Jc,Jf],[JR,J9,Ja,Jb,Jc,Jf],[V0,J9,Ja,Jb,Jc,JM,Jf],[V0,J9,Ja,Jb,Jc,Jf],[V2,J1,Ja,Jb,Jc,Jf],[Kx,Ja,Jb,Jc,Ji,Jf],[J1,Ja,Jb,Jc,0xffa8ffa8ffa8ffa8,Jf],[J1,Ja,Jb,Jc,Jf,Zq],[J1,Ja,Jb,Jc,Jf,Qf],[J1,Ja,Jc,Ji,Jf],[J9,Ja,Jb,Jc,Xs,Jf],[J9,Ja,Jb,Jc,JM,Jf,Ve],[J9,Ja,Jb,Jc,Jf,Ve],[J9,Ja,Jb,Jc,Jf,Kw],[Xa,Ja,Jb,Jc,Jf],[0xaaaaa8a8aaaaa8a8,Ja,Jb,Jc,Jf],[0xaaaaaa88aaaaaa88,Ja,Jb,Jc,Jf],[Jd,Ja,Jb,Jc,0xff00fffcff00fffc,Jf],[Jd,Ja,Jb,Jc,Zc,Jf],[Jd,Ja,Jb,Y7,Ji,Jf],[Jd,Ja,Jb,Zd,Ji,Jf],[Jd,Ja,Jc,VI,Jf,Kw],[Jd,Ja,JM,Ji,Jf,Kw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 11) (nx := s10_x_5) (decHints s10_P 177 [0x56b9b0428b2191cb,0x79520205ab3502bb,0x4325259524020f50,0x237c6b38b08b5252,0x30502733b230509c,0x2021b11b0230c7b2,0x510ab13b01232513,0x7030102108c120c1,0x1c5c20370207b3b2,0x308b9b1c0217c043,0x02535427c20fb232,0x242c5491f1010172,0x0f540f2534325215,9333458244]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 29 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[KV,Jd,Ja,Jb,Jc,Ji,Jf],[XF,Jd,Ja,Jb,Jc,Jf],[Kp,Jd,Ja,Jb,Jc,JM,Jf],[Kp,Jd,Ja,Jb,Jc,Jf],[Ql,Jd,Ja,Jb,Jc,Jf],[JC,Jd,Ja,Jb,Jc,Jf,Kw],[QL,Jd,Ja,Jb,Jc,Jf],[J6,Jd,Ja,Jb,Jq,Jc,Jf],[0x00ff00cc00ff00cc,Jd,Ja,Jb,Jc,Jf],[Qm,Jd,Ja,Jb,Jc,Jf],[Qm,Jd,Ja,Jb,Jc,Jf,Kw],[JO,Jd,Ja,Jb,Jc,Jf,Qf],[JO,Jd,Ja,Jc,Jf,Kw],[Qo,Jd,Ja,Jb,Jc,Jf],[JR,Jd,Ja,Jb,Jc,JM,Jf],[0x0f0f0c0c0f0f0c0c,Jd,Ja,Jb,Jc,Jf],[0x0f0f0f000f0f0f00,Jd,Ja,Jb,Jc,Jf],[QQ,Jd,Ja,Jb,Jc,Jf],[Ju,Jd,Ja,Jb,Jc,Ji,Jf],[Qq,Jd,Ja,Jb,Jc,Jf],[Qq,Jd,Ja,Jb,Jc,Jf,Kw],[X9,Jd,Ja,Jb,Jc,Jf],[X9,Jd,Ja,Jb,Jc,Jf,Qf],[Kx,Ja,Jb,Jc,Jf],[J1,Ja,Jb,Jq,Jc,Jf],[J1,Ja,Jb,Jc,Jf],[J9,Ja,Jb,Jc,JM,Jf],[J9,Ja,Jb,Jc,Jf],[Jd,Js,Ja,Jb,Jc,Ji,Jf],[Jd,YI,Ja,Jb,Jc,Jf,Kw],[Jd,0xcccccc00cccccc00,Ja,Jb,Jc,Jf,Qf],[Jd,Ja,0xccffccccccffcccc,Jb,Jc,Jf],[Jd,Ja,Ka,Jb,Jc,Jf],[Jd,Ja,Jb,YT,Jc,Jf],[Jd,Ja,Jb,QA,Jc,Jf],[Jd,Ja,Jb,0xf0fff0f0f0fff0f0,Jc,Jf],[Jd,Ja,Jb,K1,Jc,Jf],[Jd,Ja,Jb,Ku,Jc,Jf],[Jd,Ja,Jb,Jq,Jc,Jf,Qf],[Jd,Ja,Jb,Jc,Y7,Jf],[Jd,Ja,Jb,Jc,VI,Jf],[Jd,Ja,Jb,Jc,0xff0fff00ff0fff00,Jf],[Jd,Ja,Jb,Jc,K4,Jf],[Jd,Ja,Jb,Jc,Xs,JM,Jf],[Jd,Ja,Jb,Jc,Zd,Jf],[Jd,Ja,Jb,Jc,JM,Jf,Kw],[Jd,Ja,Jb,Jc,Ji,Jf,JV],[Jd,Ja,Jb,Jc,Xt,Jf],[Jd,Ja,Jb,Jc,Jf,Vd],[Jd,Ja,Jb,Jc,Jf,0xffff0c0cffff0c0c],[Jd,Ja,Jb,Jc,Jf,0xfffffcfcfffffcfc],[Jd,Ja,Jb,Jc,Jf,0xffffffccffffffcc],[Jd,Ja,Jb,Jc,Jf,0xfffffff0fffffff0],[Jd,Ja,Jb,JM,Ji,Jf],[Jd,Ja,K1,Jc,Jf],[Jd,Ja,Jq,Jc,Ji,Jf],[Jd,Ja,Jc,Ji,Jf,Kw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 29) (nx := s10_x_6) (decHints s10_P 691 [0x91715d4b18172c0f,0x5c16b20a0f210120,0x3044b5c9b05c0304,0x014b101014b13010,0x0521343739197921,0x2321242532b05252,0x5b3ab03123435b30,0x8c25cc3031703530,0x5bcc92b15b20c050,0x24235195bed1ed2b,0x35191fb7b7192b71,0x67d3153141313451,0xb294147eb4925373,0x3154653eb47eb493,0x1303103153593bb5,0x10491716c16c1012,0x708070cb20804930,0x1b11b041b051f290,0x010104fc280360fc,0x17215712195917fc,0x4104ec3104ecfb10,0x21301315ec30b010,0x0872860cb2304323,0x0202c0d20ac20202,0x8b524cabbc01d802,0xc29b2d047c1c60f2,0x4d24c020209c3d24,0x726ddb281b724cbb,0x52311b11b0212492,0x7b120f1721531419,0x41b0313db10150db,0x2101717a10143030,0x397275b3010303b0,0x10f62b62b32b0727,0x7072726047060474,0x23b502101bc01602,0xd4ba12124b121301,0x4293131017517515,0x136c14143eb27d43,0x32d036047071f610,0x26ddba81f304b304,0x330f4d530f675275,0x156547513c54a549,0x103b01b01414b0f5,0x0170f029235133b0,0x1301351030493b28,0x890f1040880f1310,0x4fd1cc101212b104,0xf5959483c40494fd,0x081d786047030410,0x93c2b87026b70b09,0xb7372b1071b11b73,33202]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 57 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[KV,Jd,Ja,Jb,Jc,Jf],[JC,Jd,Ja,Jb,Jc,Jf],[J6,Jd,Ja,Jb,Jc,Jf],[JO,Jd,Ja,Jb,Jc,Jf],[JR,Jd,Ja,Jb,Jc,Jf],[Ju,Jd,Ja,Jb,Jc,Jf],[Jd,Js,Ja,Jb,Jc,Jf],[Jd,Ja,Jb,Jq,Jc,Jf],[Jd,Ja,Jb,Jc,JM,Jf],[Jd,Ja,Jb,Jc,Ji,Jf],[Jd,Ja,Jb,Jc,Jf,JV],[Jd,Ja,Jb,Jc,Jf,Kw],[Jd,Ja,Jb,Jc,Jf,Qf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 57) (nx := s10_x_7) (decHints s10_P 298 [0xb32fa8e1fa50fc2f,0x314b6b16a50fdca0,0x2fa0ba8f1fa00f61,0xb37b20b30ba00f69,0x0b6802f6ac1f6dd0,0x80b60b30b5bbb3dd,0x8a86a2fa0b42fa8a,0x6ad1f683cbebac8a,0x6836cbc380b52f68,0x2f6dc6a0fcd6865b,0x04cd60b62f68b2f1,0x822fa61f603d46a6,0x86db3c26a60b82f6,0x1f8a020208a5db0f,0x9d0620b8c8d00b01,0xd6d8bbbd0f0609b2,0x01f0b0a0a0ba0b47,0xbabce0f0d488d084,0x1f86fbabad0672f0,0x60f9a8d7a901f0b1,0x21f80b83d6bf0f3c,0x04dc670c9bd7690b,0x389d1810f0f16a6a,0x8a1c00bad10b311d,0xac0f6167be0f2bac,0x61621f84d70fa9d1,0x141f89c2c0bbd12b,0xd1ab1f6160bcbd0f,0x8bd1810b80f90faa,190886609]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_8 : 13 = s10_d_8.length := rfl
def s10_d_9 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 13) (nx := s10_x_8) (decHints s10_P 21 [0x9b1c0bfbbb831f0d,0xcb80b89c7b6b2c8c,2880178956]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
def s10_x_9 := toC16 s10_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_9 : 1 = s10_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)

def s11_T : Nat := 0x19ee19ee19ee19ee
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3855,6,[0,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3855,6,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,8,11,12],[0,4,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,256,2048,4096]
def s11_QM : List Nat := [1,16,512,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_6 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 0x03ec03ec03ec03ec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1285,3,[1,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (8738,3,[2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(1285,3,[1,3],false),(8738,3,[2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,256,512]
def s12_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2]]
def s12_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 7 [16843010]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x0383ecec0383ecec
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,23,31),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (11141290,6,[1,2,4],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (655370,3,[1,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (2228258,3,[2,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (11141120,3,[1,2],true) := mkSlice (w := 17) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (83887360,3,[1,4],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (570434048,3,[2,4],false) := mkSlice (w := 9) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(2863311530,7,[1,2,3,4],false),(4278255360,6,[0,1,2,4],false),(11141290,6,[1,2,4],false),(15728880,4,[0,1,4],false),(655370,3,[1,4],false),(2228258,3,[2,4],false),(11141120,3,[1,2],true),(83887360,3,[1,4],false),(570434048,3,[2,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,s13_s_3,s13_s_4,s13_s_5,s13_s_6,s13_s_7,s13_s_8,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(3,[]),(6,[]),(2,[(3,0,2)]),(4,[]),(2,[]),(1,[]),(2,[(3,0,2),(1,3,1)]),(5,[]),(2,[(3,1,2)]),(0,[(1,0,1)]),(0,[(3,1,3),(1,4,0)]),(0,[(1,0,1),(0,4,3)]),(0,[(1,0,1),(3,4,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,16,17,23,24,25],[0,1,4,8,9,12,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,65536,131072,8388608,16777216,33554432]
def s13_QM : List Nat := [1,2,16,256,512,4096,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 15 15 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,5,4,9,7,10,8,27,15,21,25,26,6],[18,19,16,20,22,24,11,17,23,28,29,30,33,35,36,52],[53,31,37,39,41,42,48,50,54,58,63,64,32,40,44,46],[61,62,68,70,73,75,77,34,38,43,45,47,51,55,57,65],[69,71,72,74,76,79,81,49,59,60,66,67,78,80,56,84],[86,87,102,115,12,13,82,83,85,92,93,94,96,100,103,104],[105,109,110,112,113,114,116,118,119,120,121,122,123,124,125,14],[88,89,90,91,95,97,98,99,101,106,107,108,111,117,126,127],[128,129]]
def s13_d_3 : List (List Nat) := [[Ki,Ja,J0,K5],[Ki,Ka,Kz,Jf],[JC,Jm,J0,JV],[Ju,Kz,Jb,Qe],[0x8383a0a08383a0a0,Ja,Jc,Jf],[Jm,Q2,Ka,Jf],[Jm,Ja,J0,Kl],[Jm,Ja,J0,Qe],[Jm,Ka,Xi,Jc],[Jm,Xh,J0,Jc],[Kh,Ja,VD,Jf],[Kh,Ja,KZ,Jf],[Kh,Ja,J0,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 3 [12299]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 13 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[Ki,JR,Ja,Kz,Jf],[Ki,Ju,Kz,Jb,Jf],[Ki,X8,Ja,Jb,Jf],[Ki,Jm,Ja,Ka,Jf],[Ki,Jm,Ja,J0,Jf],[Ki,Kh,Ja,Jb,Jf],[Ki,Ja,Jq,Jf,K5],[XK,Ju,Ja,Jb,Jf],[0x00b300a000b300a0,Kh,Ja,Jb,Jf],[JC,Jm,Ja,Ka,Jf],[JC,Jm,Ja,J0,Jf],[JC,Jm,Jq,Jf,JV],[JC,Jd,Jb,J0,JV],[JC,Kh,Ja,Jb,Jf],[XN,Jm,Ja,Ka,Jf],[KE,Kh,Ja,Jb,Jf],[XQ,Jm,Ja,J0,Jf],[J6,Jm,Ja,Ka,Jf],[J6,Jm,Ja,J0,Jf],[J6,Kh,Ja,Jb,Jf],[KX,Ym,Ja,Jc,Jf],[KX,Jm,Ja,K4,Jf],[KX,Kh,Ja,Jc,Jf],[X0,Jm,Ja,Kl,Jf],[JR,Jm,Q2,Ja,Jf],[JR,Jm,Ja,Xi,Jc],[JR,Jm,Ja,Kl,Jf],[JR,Kh,Ja,Jc,Jf],[X5,Jm,Ja,Jf],[X6,Jm,Ja,Jf],[Vt,Kh,Ja,Jc,Jf],[Kk,Kh,Ja,Jc,Jf],[Ju,Jm,Q2,Jb,Jf],[Ju,Jm,Ja,Qy,Jc],[Ju,Jm,Ja,VD,Jf],[Ju,Jm,Ja,KZ,Jf],[Ju,Jm,Ja,Jb,Qe],[Ju,Jm,Ja,J0,Jc],[Ju,Jm,Ka,Jc,Jf],[Ju,Jm,QD,Jc,Jf],[0x33b3000033b30000,Jm,Ja,Jb,Jf],[0x33b300a033b300a0,Jm,Ja,Jb,Jf],[Yc,Kx,Ja,Jb,Jf],[QR,Jm,Ka,Jc,Jf],[Vw,Jm,Ja,J0,Jc],[Yk,Ja,K1,Jc,Jf],[Jm,Js,Ka,Jc,Jf],[Jm,Js,QD,Jc,Jf],[Jm,Ja,Qy,Jc,JV],[Jm,Ja,KZ,Jf,JV],[Jm,Ja,Jb,Qe,JV],[Jm,Ja,Jb,0xff5fcc4cff5fcc4c,Jf],[Jm,Ja,J0,Jc,K5],[Jm,Ja,J0,Jc,JV],[Jm,Ja,Jq,Kl,Jf],[Jm,Ja,Jq,Qe,Jf],[Jm,Ka,Kz,Jc,Jf],[Jm,Xh,Jq,Jc,Jf],[Jd,0xc3c3f0f0c3c3f0f0,Ja,Jc,Jf],[Jd,Ja,VD,K1,Jf],[Jd,Ja,Jb,J0,Kl],[Kh,Ja,JZ,Jc,Jf],[Kh,Ja,Jb,K4,Jf],[Kh,Ja,Jq,Jc,Jf],[Q2,Ja,Jb,Jf,K5],[Ja,Kz,Jb,Qe,Jf],[Ja,Jb,Kl,0xffb3a0a0ffb3a0a0,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 13) (nx := s13_x_3) (decHints s13_P 61 [0xb38b0935b037b0eb,0xecb1b4210b0b9b67,0xb0db8b30a6b423b0,0x0b026baba5b3b2b6,0x0abdb7b9b61b41cb,0x0000035b109a2b1b]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 67 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[0x008800aa008800aa,Ju,Kx,Ja,Jb,Jf],[XJ,Ja,Jb,Kl,Jf],[XJ,Ja,Jb,Jf],[Ki,JR,Jm,Ja,Jf],[Ki,Ju,Jm,Ja,Jb,Jf],[Ki,Jm,Ja,Jb,Jf,JV],[Ki,Jm,Ja,Jq,Jf],[Ki,Ja,Kz,Jb,Jf],[Ki,Ja,Jb,Jf,K5],[XK,Ja,Jb,Jf],[JC,JR,Jm,Ja,Jf],[JC,Ju,Kx,Ja,Jb,Jf],[JC,Ju,Jm,Ja,Jb,Jf],[JC,Qq,Jd,Ja,Jb,Jf],[JC,Jm,Ja,Jb,Jf,JV],[JC,Jm,Ja,Jq,Jf],[JC,Jd,Ja,Ka,Jb,Jf],[JC,Jd,Ja,Jb,J0,Jf],[JC,Jd,Jb,Jq,Jf,JV],[XN,Jd,Ja,Ka,Jb,Jf],[KE,Ju,Kx,Ja,Jb,Jf],[KE,Ju,Jm,Ja,Jb,Jf],[KE,Jm,Ja,Jb,Jf,JV],[XQ,Jd,Ja,Jb,J0,Jf],[J6,JR,Jm,Ja,Jf],[J6,Ju,Kx,Ja,Jb,Jf],[J6,Ju,Jm,Ja,Jb,Jf],[J6,Jm,Ja,Jq,Jf],[J6,Jd,Ja,Ka,Jb,Jf],[J6,Jd,Ja,Jb,J0,Jf],[KX,Ju,Jm,Ja,Jc,Jf],[KX,Kx,Ja,Jb,Jc,Jf],[KX,Jd,YD,Ja,Jc,Jf],[KX,Jd,Ja,Jb,K4,Jf],[X0,Jd,Ja,Jb,Kl,Jf],[JR,Ju,Jm,Ja,Jc,Jf],[JR,QR,Jm,Ja,Jc,Jf],[JR,Jm,Js,Ja,Jc,Jf],[JR,Jm,Ja,Kz,Jc,Jf],[JR,Jd,Ja,KZ,Jf],[JR,Jd,Ja,Jb,Kl,Jf],[X5,Jd,Ja,Jb,Jf],[X6,Jd,Ja,Jb,Jf],[0x1313000013130000,Jm,Ja,Jb,Jc,Jf],[0x22a222a222a222a2,Ja,Jb,Jf],[0x22aa222222aa2222,Ja,Jb,Jf],[Vt,Ju,Jm,Ja,Jc,Jf],[Vt,Jd,Ja,K1,Jc,Jf],[Kk,Ju,Jm,Ja,Jc,Jf],[Kk,Jm,Ja,Jc,Jf,JV],[Kk,Jd,Ja,Xr,Jf],[0x30f0303030f03030,Jd,Ja,Jf],[Ju,Yc,Jd,Ja,Jb,Jf],[Ju,QR,Jm,Jb,Jc,Jf],[Ju,Yk,Ja,Jb,Jc,Jf],[Ju,Ym,Ja,Jb,Jc,Jf],[Ju,Kx,Ja,Jb,K4,Jf],[Ju,0x8a8aaaaa8a8aaaaa,Ja,Jb,Jc,Jf],[Ju,Jm,Ja,JZ,Jc,Jf],[Ju,Jm,Ja,Jb,K4,Jf],[Ju,Jm,Ja,Jq,Jc,Jf],[Ju,Jm,Kz,Jb,Jc,Jf],[Ju,V6,Ja,Jb,Jc,Jf],[Ju,0xa2a2a0a0a2a2a0a0,Ja,Jb,Jc,Jf],[Ju,J1,Ja,Jb,Jc,Jf],[Ju,0xa8a8aaaaa8a8aaaa,Ja,Jb,Jc,Jf],[Ju,Jd,Ja,Qy,Jb,Jc],[Ju,Jd,Ja,VD,Jb,Jf],[Ju,Jd,Ja,KZ,Jb,Jf],[Ju,Jd,Ja,Jb,J0,Jc],[Ju,Jd,Ja,Jb,Xr,Jf],[Ju,Jd,Ka,Jb,Jc,Jf],[Ju,Jd,Jb,QD,Jc,Jf],[Ju,Kh,Ja,Jb,Jc,Jf],[X8,Jm,Ja,Jb,Jc,Jf],[Qq,Jd,Ja,Jb,0xff33ff30ff33ff30,Jf],[0x33f3000033f30000,Jd,Ja,Jb,Jf],[QR,Ja,Jb,Jc,Jf,K5],[Vw,Jm,Ja,Jq,Jc,Jf],[Vw,Ja,Kz,Jb,Jc,Jf],[0x5f5f4c4c5f5f4c4c,Jm,Ja,Jb,Jc,Jf],[Kx,Ja,Jb,K1,Jc,Jf],[Jm,Yn,Ja,Jb,Jc,Jf],[Jm,0xb3b30000b3b30000,Ja,Jb,Jc,Jf],[Jm,Kh,Ja,Jb,Jc,Jf],[Jm,Xf,Ja,Jb,Jf],[Jm,Q2,Ja,Jb,Jf],[Jm,Js,Ja,JZ,Jc,Jf],[Jm,Js,Kz,Jb,Jc,Jf],[Jm,Ja,Qy,Jc,Jf],[Jm,Ja,Ka,Jc,Jf],[Jm,Ja,Xh,Jb,Jc,Jf],[Jm,Ja,Xi,Jb,Jc,Jf],[Jm,Ja,0xececa0a0ececa0a0,Jb,Jc,Jf],[Jm,Ja,KZ,Jf],[Jm,Ja,Jb,Kl,Jf],[Jm,Ja,Jb,Qe,Jf],[Jm,Ja,J0,Jc,Jf],[Jm,Ja,QD,Jc,Jf],[Jm,Ja,Jq,Jc,Jf,K5],[Jm,Ja,Jq,Jc,Jf,JV],[V6,Js,Ja,Jb,Jc,Jf],[Yn,Ja,Jb,Jc,Jf],[J1,Ja,Jb,Jc,Jf,JV],[Jd,Js,Ka,Jb,Jc,Jf],[Jd,Js,Jb,QD,Jc,Jf],[Jd,Ja,Qy,Jb,Jc,JV],[Jd,Ja,KZ,Jb,Jf,JV],[Jd,Ja,Jb,K1,K4,Jf],[Jd,Ja,Jb,J0,Jc,JV],[Jd,Ja,Jb,Jq,Kl,Jf],[Jd,Ja,Jb,Kl,0xfff3f0f0fff3f0f0,Jf],[Jd,Ja,Jb,0xff33f030ff33f030,Jf],[Kh,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 67) (nx := s13_x_4) (decHints s13_P 497 [0xc030531015303b1f,0x0f031f30b025b388,0x040f37b208b10f30,0x26b01b8d16203f0f,0xf0b037b10121f060,0x03030cb301b303a0,0xb39c043d209b3102,0x03b50d20ebcc302a,0xab22b13b0250f042,0x0ffb4a3b1a2bad40,0xd306c202020c0213,0x2126420cd3030321,0x7c4c5c01c21d301c,0x402c9d2c30423c2c,0xec23ac5c02dd013c,0x20b02360f05d2020,0xd039c010210432d0,0xc12301560293d03e,0x04dbc209d40fdbcd,0x30f1060410620fc6,0xf40342c0940e0f14,0xc0f43c0bddc30290,0x920137b04c20211f,0xf301bc0204032020,0x104ccc4230c0f480,0x209bd7cfddc05c9b,0x602170f09012cb60,0x1303e0f402030d0f,0x31410128b9020902,0xf1020f101a0f0101,0x0420136d0428c000,0xb23ec60f0404bcfc,0x70f1d20fb5c5dab5,0xd0cc0d1022d13120,0x21f9cdd0150fb0fe,0x80810f40f18d0303,0x7d2b20d0f01f6b21,0x4204dc6d041c6c4c,0x2027d3b02101f1b0,0xfc6d5d0203131304,0xa7d080f30202010d,0x9310103ad410150f,0x90f0ceb4d11fdb7c,52652]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 114 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[KV,Jm,Ja,Jb,Jc,Jf],[Ki,Jm,Ja,Jb,Jf],[JC,JR,Jd,Ja,Jb,Jf],[JC,Ju,Jd,Ja,Jb,Jf],[JC,Jm,Ja,Jb,Jf],[JC,Jd,Ja,Jb,Jq,Jf],[JC,Jd,Ja,Jb,Jf,JV],[JC,Jd,Ja,Jb,Jf,Kw],[KE,Kk,Jd,Ja,Jf],[KE,Ju,Jd,Ja,Jb,Jf],[KE,Jm,Ja,Jb,Jf],[KE,Jd,Ja,Jb,Jf,JV],[KE,Jd,Ja,Jq,Jf],[J6,JR,Jd,Ja,Jb,Jf],[J6,Ju,Jd,Ja,Jb,Jf],[J6,Jm,Ja,Jb,Jf],[J6,Jd,Ja,Jb,Jq,Jf],[KX,Ju,Jd,Ja,Jb,Jc,Jf],[JR,Kk,Jd,Ja,Jc,Jf],[JR,Ju,Jd,Ja,Jb,Jc,Jf],[JR,Jm,Ja,Jc,Jf],[JR,Jd,Js,Ja,Jb,Jc,Jf],[Vt,Ju,Jd,Ja,Jb,Jc,Jf],[Kk,Ju,Jd,Ja,Jb,Jc,Jf],[Kk,Jm,Ja,Jc,Jf],[Kk,Jd,Ja,Jb,Jc,Jf,JV],[Ju,Kx,Ja,Jb,Jc,Jf],[Ju,Jm,Ja,Jb,Jc,Jf],[Ju,Jd,YD,Ja,Jb,Jc,Jf],[Ju,Jd,Ja,JZ,Jb,Jc,Jf],[Ju,Jd,Ja,Jb,K1,Jc,Jf],[Ju,Jd,Ja,Jb,Jq,Jc,Jf],[Ju,Jd,Ja,Jb,K4,Jf],[Qq,Jd,Ja,Jb,Jc,Jf],[0x3f3f00003f3f0000,Jd,Ja,Jb,Jc,Jf],[QR,Jm,Ja,Jb,Jc,Jf],[Vw,Jm,Ja,Jb,Jc,Jf],[Kx,Ja,Jb,Jc,Jf],[Jm,Js,Ja,Jb,Jc,Jf],[Jm,Ja,Kz,Jb,Jc,Jf],[Jm,Ja,JZ,Jc,Jf],[Jm,Ja,Jb,Jc,Jf,K5],[Jm,Ja,Jb,Jc,Jf,JV],[Jm,Ja,Jq,Jc,Jf],[V6,Ja,Jb,Jc,Jf],[QX,Ja,Jb,Jc,Jf],[J1,Ja,Jb,Jc,Jf],[0xaaaa2222aaaa2222,Ja,Jb,Jc,Jf],[0xaaaaa0a0aaaaa0a0,Ja,Jb,Jc,Jf],[Jd,Xf,Ja,Jb,Jf],[Jd,0xcc0ccc0ccc0ccc0c,Ja,Jb,Jf],[Jd,Js,Ja,JZ,Jb,Jc,Jf],[Jd,Ja,0xccccfcfcccccfcfc,Jb,Jc,Jf],[Jd,Ja,Qy,Jb,Jc,Jf],[Jd,Ja,Ka,Jb,Jc,Jf],[Jd,Ja,0xf000f0f0f000f0f0,Jb,Jf],[Jd,Ja,KZ,Jb,Jf],[Jd,Ja,JZ,Jq,Jc,Jf],[Jd,Ja,0xf0f03030f0f03030,Jc,Jf],[Jd,Ja,Jb,0xf3f30000f3f30000,Jc,Jf],[Jd,Ja,Jb,J0,Jc,Jf],[Jd,Ja,Jb,QD,Jc,Jf],[Jd,Ja,Jb,Jq,Jc,Jf,JV],[Jd,Ja,Jb,Xr,Jf],[Jd,Ja,Jb,Kl,Jf],[Jd,Ja,YT,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 114) (nx := s13_x_5) (decHints s13_P 832 [0x10121024fa3f164f,0x4f05d3f031313210,0x25b06b8b11bdb9b1,0x6c20820fdc03030f,0x3b5c1f132022b031,0xf62f02013a102030,0x3f0412b0afb10c72,0xf1231d2011c010c3,0x303131c1fb531303,0x0eb312044f303232,0x31201f10240f1502,0x133c1020302cd1f1,0x31203c7c10202020,0x216123031317c231,0x1ed2034308210126,0x0302d3131308c232,0x31ac0222f039c102,0x141ac0232018c09c,0xf351f21f10233d20,0x4fdbc00f24d43f41,0xd101202043024010,0x052f2cc3020351fb,0x34c2b8305b210f5c,0x3d2f120b2f18c2cc,0xf361f70f1230424c,0xb0f31235d46d04b0,0x042f4bb01fc20201,0xd230f2f3104fc0d1,0x60f34d12f0302010,0x1313b0b550f8d150,0x54fc3f53f02d2c53,0x080f4fd205d38dec,0x1afcad6b57d90f15,0x02049ccc9d3c5313,0xd2020203138d400f,0xf026d12f913161f9,0xfad202020111f913,0x03060f1341f131a0,0x5b1f1380f13bc13f,0x323eb2323073f231,0x140bb1bb14140101,0x47d1041e1f01b3f3,0xf4080ece3f13010f,0x053105080f1f4302,0x121012132f604f05,0x10164c71f1631510,0x90f32f04bb02f9b0,0x2f05c4ec3f3f04bb,0xe1f04809d371f049,0x063f3104a2f303db,0xf93f308b30232303,0x30307c3531fb0d81,0x01b210bb10323232,0x2ad81f10c2f1fa2f,0xbd3b2f02020ac82f,0x20a0fc2f10202102,0x22fe0f3230206010,0x1512d0f1313f0f01,0xf04202071f21083f,0xf0303043040131e2,0x04b0ff2f04212142,0xf6c291f52f291f04,0x10ed20140cd51fd2,0x03f1010162f03130,0x1020414dc31f0c1f,0xa1f1212120410232,0x3f1d20101a1f82f2,0xf092f43d20dd41f2,0xf81f042120461fe2,0x230323f13201c1c2,0xf312140f23ab2021,0x33f1cb7b72f542d1,0xf3c0f34f05131530,18948384]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 66 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[KV,Jd,Ja,Jb,Jc,Jf],[0x0000f0f00000f0f0,Jd,Ja,Jb,Jc,Jf],[JC,Jd,Ja,Jb,Jf],[KE,Jd,Ja,Jb,Jf],[J6,Jd,Ja,Jb,Jf],[JO,Jd,Ja,Jb,Jc,Jf],[JR,Jd,Ja,Jb,Jc,Jf],[Kk,Jd,Ja,Jb,Jc,Jf],[Ju,Jd,Ja,Jb,Jc,Jf],[Jm,Ja,Jb,Jc,Jf],[Jd,Q1,Ja,Jb,Jc,Jf],[Jd,Js,Ja,Jb,Jc,Jf],[Jd,Ja,JZ,Jb,Jc,Jf],[Jd,Ja,Jb,Jq,Jc,Jf],[Jd,Ja,Jb,Jc,Jf,JV],[Jd,Ja,Jb,Jc,Jf,Kw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 66) (nx := s13_x_6) (decHints s13_P 322 [0x9d0121f26d151b0f,0x0101f31310b35171,0xf60f74b303042507,0x05b1b108b16b4ba0,0xb11f7540f74bcb9b,0x20ab3b1db0a202b4,0x6c10c4b8d0d74b20,0x2e0f152eb30fb310,0x812101280f131517,0x284872150f2d0f02,0x232cd33ccb1c282c,0x18c7d030507020eb,0x9c501cdb4dd2d104,0xf50ed1d2fd07c34c,0x5b5dd4d1ac515700,0x0fb5cd33dab53131,0x210f31f07b4bccdc,0x0b30f5c6b4b8c0ec,0xc4b2c20220f02bac,0x412c0f1307050200,0x16315171510125c1,0x190f20f0163c3f0f,0x270503d3f0f070f4,0x1bb5d20ec2bb0430,0x570fa24dbd18b202,0xbd130f36c23ad272,0x532303b35311b32d,0xbc2139b25fc32373,7492483]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 16 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 16) (nx := s13_x_7) (decHints s13_P 18 [0xcb9b8beb2bab4b6c,0xb7b0ca5bdb0bfb3b,1713]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := toC16 s13_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_8 : 1 = s13_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 0xbebebebebebebebe
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (85,3,[1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(85,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,128]
def s14_QM : List Nat := [1,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 3 6 2 4 (ofL [1365]) (ofL [4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_3 : List (List Nat) := [[Jd,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x1bee1bee1bee1bee
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12336,3,[0,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (20560,3,[1,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3855,4,[0,1,3],false),(12336,3,[0,3],false),(20560,3,[1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,s15_s_1,s15_s_2,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s15_QM : List Nat := [1,16,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 5 [8451]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0x06fa06fa06fa06fa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3840,3,[0,1],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17476,3,[2,3],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(3840,3,[0,1],false),(17476,3,[2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s16_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2]]
def s16_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 3 [18]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 0xacacacacacacacac
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128]
def s17_QM : List Nat := [1,2,16,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[Jd,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 0x068e068e068e068e
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (255,4,[0,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3840,3,[0,1],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(255,4,[0,1,2],false),(43690,3,[3,2,1],true),(52428,3,[3,2,0],true),(3840,3,[0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_s_0,s18_s_1,s18_s_2,s18_s_3,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,7,9,10],[0,4,5,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,128,512,1024]
def s18_QM : List Nat := [1,16,32,64,256,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,1,4,5,3]]
def s18_d_3 : List (List Nat) := [[Jd,Ja,KA,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 1 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[JS,Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 6 [2101300]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (decHints s18_P 9 [269505076]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0x068efafa068efafa
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (3435921408,3,[3,2,0],true) := mkSlice (w := 18) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (4456516,3,[2,4],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (201329664,3,[0,4],false) := mkSlice (w := 10) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (251658240,3,[0,1],false) := mkSlice (w := 24) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (1140868096,3,[2,4],false) := mkSlice (w := 10) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(16711935,7,[0,1,2,4],false),(3435973836,6,[0,2,3,4],false),(4278255360,6,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false),(16711680,4,[0,1,2],false),(3342387,3,[0,2,4],false),(855651072,3,[0,2,4],false),(2863267840,3,[3,2,1],true),(3435921408,3,[3,2,0],true),(4456516,3,[2,4],false),(201329664,3,[0,4],false),(251658240,3,[0,1],false),(1140868096,3,[2,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_s_0,s19_s_1,s19_s_2,s19_s_3,s19_s_4,s19_s_5,s19_s_6,s19_s_7,s19_s_8,s19_s_9,s19_s_10,s19_s_11,s19_s_12,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(9,[]),(7,[]),(10,[]),(6,[]),(0,[(0,1,3)]),(3,[]),(8,[]),(2,[]),(1,[]),(4,[]),(12,[]),(0,[(1,0,2)]),(3,[(0,0,1),(1,4,2)]),(3,[(0,0,1)]),(0,[(3,0,3),(1,4,2)]),(5,[]),(0,[(3,0,3)]),(0,[]),(0,[(0,1,3),(1,4,2)]),(0,[(2,1,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(1,0,2),(0,5,3)]),(0,[(0,1,3),(1,0,2)]),(0,[(3,0,2)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(0,[(0,1,3),(0,2,3),(1,4,2)]),(0,[(0,1,2)]),(0,[(1,0,2),(3,4,3)]),(0,[(1,0,2),(0,4,3)]),(0,[(3,2,3),(1,0,2)]),(0,[(0,1,3),(0,2,3),(1,0,2)]),(0,[(3,1,3)]),(0,[(3,0,3),(1,0,2)]),(0,[(3,0,2),(3,4,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,19,23,25,26],[0,2,8,10,16,20,21,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,8388608,33554432,67108864]
def s19_QM : List Nat := [1,4,256,1024,65536,1048576,2097152,4194304,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 36 36 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4,11,5,7,6,10,9,8,16,36,38,47],[39,40,41,42,45,52,14,46,50,51,12,17,37,43,48,13],[19,44,49,53,54,56,59,66,77,18,57,58,60,61,62,65],[67,68,69,76,15,20,22,23,24,55,64,70,72,73,75,79],[80,82,86,87,21,25,27,29,30,32,33,34,63,71,74,78],[81,83,84,85,88,89,90,94,26,28,31,35,91,92,93,95],[96,97,98,99,100,101,102,103,104,105]]
def s19_d_4 : List (List Nat) := [[Vp,KK,Jb,Jc,Jf],[Vp,JS,Jb,Jc,Jf],[QV,Js,Jb,Jz,Jc],[KK,Jd,JZ,Ku,Jc],[KK,Js,JZ,Jz,Jc],[KK,Qz,JZ,Jb,Jc],[KK,Jz,Ku,Jc,Jf],[JS,Jz,Ku,Jc,Jf],[Jd,Js,JZ,YX,Jc],[Jd,Js,JZ,Xn,Jc],[Jd,Js,JZ,VF,Jc],[Jd,Js,Jb,Q7,Jc],[Jd,Js,Q7,VF,Jc],[Jd,Js,Q7,KA,Jc],[Jd,Js,Q8,Ku,Jc],[Jd,Ja,Q8,Ku,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 11 [0x000003102102022b]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 16 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[XS,Jd,Ja,Jb,Jc,Jf],[XS,Jd,Ja,KA,Jc,Jf],[JH,Vu,Js,Jb,Jc,Jf],[VU,VX,Jd,Jb,Jc,Jf],[JO,QV,Jd,Jb,Jc,Jf],[JO,J8,Jd,Jb,Jf],[JO,Jd,Ja,Xq,Jc,Jf],[Vp,Jd,Js,Jb,Jc,Jf],[Vp,Jd,Ja,Jb,Jc,Jf],[JR,JS,Ja,Jz,Jc,Jf],[JR,Jd,Ja,KA,Jc,Jf],[VX,Jd,Js,JZ,Jb,Jc],[Ju,Jd,Jb,Za],[0x3737000037370000,Jd,Ja,Jb,Jc,Jf],[Vu,Jd,Js,JZ,Jb,Jc],[0x55dd000055dd0000,Jd,Ja,Jb,Jf],[QV,Jd,Js,Jb,Jc],[QV,Ja,Jb,Jz,Jc,Jf],[KK,Jd,Js,JZ,Jb,Jc],[KK,Jd,Jb,Ku,Jc,Jf],[KK,Js,Jb,Jz,Jc,Jf],[KK,Qz,Jb,Jc,Jf],[JS,Jd,Jb,Ku,Jc,Jf],[JS,Js,Jb,Jz,Jc,Jf],[JS,Qz,Jb,Jc,Jf],[V3,Ja,Jb,Jz,Jc,Jf],[J8,Jd,Js,Jb,Jf],[0xaa22aaaaaa22aaaa,Jd,Js,Jb,Jf],[Jd,YF,Js,Jb,Jf],[Jd,YF,Ja,Jb,Jf],[Jd,YG,Js,Jb,Jf],[Jd,Js,Ja,Jb,Q8,Jc],[Jd,Js,Qz,JZ,Jb,Jc],[Jd,Js,JZ,Jz,Jc],[Jd,Js,JZ,Ku,Jc],[Jd,Js,Jb,YX,Jc,Jf],[Jd,Js,Jb,Xn,Jc,Jf],[Jd,Js,Jb,YY,Jc],[Jd,Js,Jb,VF,Jc,Jf],[Jd,Js,Jb,KA,Jc,Jf],[Jd,Js,Jb,Q8,Jc],[Jd,Js,Jb,Kl],[Jd,Js,VF,Jc,Jf],[Jd,Js,KA,Jc,Jf],[Jd,Js,Jz,Ku,Jc,Jf],[Jd,Ja,Jb,Xn,Jc,Jf],[Jd,Ja,Jb,0xf7f7f0f0f7f7f0f0,Jc,Jf],[Jd,Ja,Jb,Q7,Jc,Jf],[Jd,Ja,Jb,0xf8f8fcfcf8f8fcfc,Jc,Jf],[Jd,Ja,Q7,KA,Jc,Jf],[Jd,Ja,Jz,Ku,Jc,Jf],[Ja,Jb,0xfa50fa50fa50fa50,Jz,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 16) (nx := s19_x_4) (decHints s19_P 179 [0x22b30101051310ab,0x9b11b01796c0101c,0x3b10453b1b401290,0xb05b16b7b09cb04b,0x1216b28b3b015b28,0x322c3b322c07b2b2,0x30404304101c2121,0x0bdeb30130431301,0xf710e0f026b0927b,0x0b0f0b0f275b20e0,0x14ccb01019b036c7,0x0bd1db0bd4b014b3,0x141b4c3c4141b012,0x4104bdb108b4c7c4,0x000123eb402c47c1]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 52 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[JN,JH,Ja,Jb,Jf],[JN,Ju,Jd,Jb,Jf],[JN,KP,Jd,Ja,Jb,Jf],[JN,Jd,Js,Ja,Jb,Jf],[JN,Jd,Js,Jb,Jf],[JN,Jd,Ja,Jb,Jz,Jf],[JN,Ja,Jb,Jz,Jf],[XM,Jd,Js,Ja,Jb,Jf],[XM,Jd,Js,Jb,Jf],[JC,JO,Jd,Jb,Jf],[JC,KP,Jd,Ja,Jb,Jf],[JC,Jd,Js,Jb,Jf],[JC,Jd,Ja,Jb,Jz,Jf],[XP,Jd,Ja,Jb,Jz,Jf],[J6,Jd,Ja,Jb,Jz,Jf],[0x0404040404040404,Jd,Ja,Jb,Jc,Jf],[0x0505000005050000,Jd,Ja,Jb,Jc,Jf],[JH,KP,Ja,Jb,Jc,Jf],[JH,Jd,Js,Jb,Jc,Jf],[VU,Jd,Js,Jb,Jc,Jf],[VU,Jd,Ja,Jb,Jc,Jf],[JO,KP,Jd,Ja,Jb,Jc,Jf],[JO,JS,Jd,Jb,Jc,Jf],[JO,Jd,Js,Jb,Jc,Jf],[JR,Vv,Jd,Ja,Jb,Jc,Jf],[JR,JS,Jd,Ja,Jb,Jc,Jf],[JR,Jd,Ja,Jz,Jc,Jf],[VX,Jd,Js,Jb,Jc,Jf],[Ju,Jd,Jb,Jz,Jc,Jf],[Vu,Jd,Js,Jb,Jc,Jf],[Vu,Jd,Ja,Jb,Jc,Jf],[Vv,Jd,Js,Jb,Jc,Jf],[Vv,Ja,Jb,Jz,Jc,Jf],[KP,V3,Jd,Ja,Jb,Jc,Jf],[KP,Jd,Ja,Jb,Xq,Jc,Jf],[KP,Jd,Ja,Jb,0xff55ff00ff55ff00,Jf],[KP,Ja,Jb,Jz,Jc,Jf],[0x7070707070707070,Jd,Ja,Jc,Jf],[QV,Jd,Ja,Jb,Jc,Jf],[KK,Jd,Js,Jb,Jc,Jf],[JS,Jd,Js,Jb,Jc,Jf],[JS,Ja,Jb,Jz,Jc,Jf],[V3,Jd,Ja,Jb,Jc,Jf],[Vx,Jd,Jb,Jc,Jf],[0xaa00aaaaaa00aaaa,Jd,Ja,Jb,Jf],[J8,Jd,Ja,Jb,Jf],[Yq,Ja,Jb,Jz,Jc,Jf],[Jd,Xe,Ja,Jb,Jz,Jc,Jf],[Jd,Xe,Ja,Jb,Jc,Jf],[Jd,Xf,Ja,Jb,Jf],[Jd,YG,Ja,Jb,Jf],[Jd,Js,Ja,Jb,Jz,Jc,Jf],[Jd,Js,Qz,Jb,Jc,Jf],[Jd,Js,JZ,Jb,Jc],[Jd,Js,Jb,Jz,Jc,Jf],[Jd,Js,Jb,Ku,Jc,Jf],[Jd,Ja,0xeaeaeaeaeaeaeaea,Jb,Jc,Jf],[Jd,Ja,Qz,Jb,Jc,Jf],[Jd,Ja,JZ,Jz,Jc,Jf],[Jd,Ja,Jb,YY,Jc,Jf],[Jd,Ja,Jb,Xq,Jc,Jf],[Jd,Ja,Jb,KA,Jc,Jf],[Jd,Ja,Jb,Q8,Jc,Jf],[Jd,Ja,Jb,0xfafaaaaafafaaaaa,Jc,Jf],[Jd,Ja,Jb,0xfafaf0f0fafaf0f0,Jc,Jf],[Jd,Ja,Jb,Ku,Jc,Jf],[Jd,Ja,Jb,Kl,Jf],[Jd,Ja,Jb,Za,Jf],[Jd,Ja,KA,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 52) (nx := s19_x_5) (decHints s19_P 680 [0x019013c01010191f,0x0cc1b04d1b120101,0x0102121fd0630401,0x3080f3201010dd21,0x611f050405195010,0x151037b050474dc0,0x471dc063d0101010,0x0150103101315010,0x5203050925012305,0x0c0f2c0f02412121,0x120f010147101012,0x1b3041210510103b,0xb34341210404045b,0x1430108b43432031,0x40124136b1010134,0x129012034041b130,0xb01019b09cb342b0,0x7021f74020f1f029,0x02014b5b71417670,0x4216202010f47092,0x1215051f4db243b2,0x4521412620121412,0x1421232121232123,0x2d2520105029d025,0x1210102001f101f0,0xabbb6b8c152b60f0,0xb10161041f31f451,0xcbb4edac1fc71abb,0x10161040f30f4019,0x40dbc11d71abbb10,0x3bc1238c10131bb3,0x42d51071f451319b,0xb1939161002f03bb,0x321201202103d7be,0x51417c0431251b51,0x0bc21cc34d131936,0x130cd1245172470f,0x0262c2072fc415d0,0x0f7d0db4b6d9c6d2,0x202ac090f00f0a09,0xcd7d010cd72450f0,0xc271050f7ed08d20,0x0a705c00f0430705,0x2070721d10121023,0x12327d030232566c,0x4148b09d020120f0,0x1cb4c330f10209d1,0xd0f1242312b061f3,0x20302320d0f8d5d0,0x27170f30d0620101,0x101035c0405c035c,0x3c014d010c901dc0,0x00511c4c81f540f1]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 69 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[JN,Jd,Ja,Jb,Jf],[JC,Jd,Ja,Jb,Jf],[J6,Jd,Ja,Jb,Jf],[JH,Jd,Ja,Jb,Jc,Jf],[JO,Jd,Ja,Jb,Jc,Jf],[JR,Jd,Ja,Jb,Jc,Jf],[Ju,Jd,Jb,Jc,Jf],[Vv,Jd,Ja,Jb,Jc,Jf],[Kq,Jd,Ja,Jb,Jc,Jf],[KP,Jd,Ja,Jb,Jc,Jf],[JS,Jd,Ja,Jb,Jc,Jf],[Jm,Jd,Ja,Jb,Jc,Jf],[Yq,Jd,Ja,Jb,Jc,Jf],[Jd,Q1,Ja,Jb,Jc,Jf],[Jd,Js,Ja,Jb,Jc,Jf],[Jd,Js,Jb,Jc,Jf],[Jd,Ja,JZ,Jb,Jc,Jf],[Jd,Ja,Jb,Jz,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 69) (nx := s19_x_6) (decHints s19_P 327 [0xb7b1c2f70f0b6e2f,0xc106b5b33b0102b8,0x3c1b2f0b651f0b01,0x50f0b04b9bacb010,0x81fb18380db5681f,0x35109c8c2b1042f1,0x3fc013ad0d30aceb,0x01acab0103adbc9b,0x0a0f0a0f3d01d32d,0x8f0f81cf0f0fd16a,0x6d10cc1610beb101,0x0f3a0fb0511d235d,0xc2030dd0130dd0b4,0xb252f00f041f7d1c,0x10f210c0b21f0c0a,0x0cfc10813b0c08c1,0x0f0d2f62f180c8cb,0x0ddc31f1010b1612,0xf101010512dbb38d,0x1060f1810b161092,0x0ad0e1f3122f0818,0x5da8dcc4132f7103,0xc4a2f7085b6080f1,0xb6a6bca010b2c60a,0x4d11f91f30f83a84,0xed12f086b69cb1f0,0xf0182f3a1f86a6c6,0x6ddc1a1f030d1fc1,0x10f60f28b7bfb010,0xfb1eb271f61f1310,0xc1f0fd50b1f80f3c,0xb2072f210b7cfb3d,901050]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 18 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 18) (nx := s19_x_7) (decHints s19_P 29 [0xc6c5b8c4b2cacb9c,0xcec6ba7c9b83c2be,0x7b8abec8ba8ebdb1,15340]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_x_8 := toC16 s19_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_8 : 1 = s19_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 0x0356abde0356abde
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (65535,8,[0,1,2,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(65535,8,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_s_0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,6,7,8,9,11,13,15,17,18,20,22,24,25],[0,5,10,12,14,16,19,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,64,128,256,512,2048,8192,32768,131072,262144,1048576,4194304,16777216,33554432]
def s20_QM : List Nat := [1,32,1024,4096,16384,65536,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1]]
def s20_d_8 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1]) s20_cfg (LevelN_nil true s20_T 7) rfl rfl (by decide +kernel)
def s20_x_8 := toC16 s20_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_8 : 1 = s20_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 0x1efa1efa1efa1efa
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17476,3,[2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (21760,3,[1,2],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(17476,3,[2,3],false),(21760,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_s_0,s21_s_1,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s21_QM : List Nat := [1,4,256,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2]]
def s21_d_5 : List (List Nat) := [[Jd,Ja,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 3 [18]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 0x1beeffcc1beeffcc
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,25,29),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (4278190080,3,[2,1,0],true) := mkSlice (w := 24) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (84213760,3,[1,3],false) := mkSlice (w := 16) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (538976288,3,[3,4],false) := mkSlice (w := 5) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (808452096,3,[0,3],false) := mkSlice (w := 20) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(252645135,6,[0,1,3,4],false),(4042322160,6,[1,0,3,4],false),(4294901760,6,[0,1,2,3],false),(4278190080,3,[2,1,0],true),(84213760,3,[1,3],false),(538976288,3,[3,4],false),(808452096,3,[0,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_s_0,s22_s_1,s22_s_2,s22_s_3,s22_s_4,s22_s_5,s22_s_6,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(2,[]),(3,[]),(4,[]),(1,[]),(0,[]),(0,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25,27,28],[0,1,4,5,16,20,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s22_QM : List Nat := [1,2,16,32,65536,1048576,67108864,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 8 8 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s22_d_6 : List (List Nat) := [[JT,Jd,Ja,Jb,Jc,Jf],[Jd,Ja,Jb,Jc,JM,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 19 [0x0202010702070218,50]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 2 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 2) (nx := s22_x_6) (decHints s22_P 15 [0x045689041313561a]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 1 = s22_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 0x003ec8fe003ec8fe
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1145324612,3,[4,3,2],true) := mkSlice (w := 2) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (2694881440,3,[4,3,1],true) := mkSlice (w := 5) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (5570560,3,[1,2],false) := mkSlice (w := 16) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(3855,4,[0,1,3],false),(1145324612,3,[4,3,2],true),(2694881440,3,[4,3,1],true),(5570560,3,[1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_s_0,s23_s_1,s23_s_2,s23_s_3,s23_s_4,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(3,[]),(2,[]),(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,11,14,15,17,18,19,20,21],[0,8,9,10,12,13,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,2048,16384,32768,131072,262144,524288,1048576,2097152]
def s23_QM : List Nat := [1,256,512,1024,4096,8192,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,0,2,3,5,13,6,8,7,10,12,9,11,4,14,17],[20,21,15,16,18,19,22]]
def s23_d_4 : List (List Nat) := [[KV,JO,Ja,Jz,Jc],[XE,X7,Ja,Jb,Jc],[Xb,Js,Ja,Jb,Jc],[YH,Ja,Jz,Jc,Jf],[0xcccc0404cccc0404,Ja,Jb,Jz,Jc],[Ja,Jb,0xfa32fa32fa32fa32,Jc,Jf],[Ja,Jb,0xfafa3232fafa3232,Jz,Jc],[Ja,Jz,Jc,VI,Jf],[Ja,Jz,JM,Ji,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 6 [66052]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 9 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[KV,JO,Jd,Ja,Jb,Jc],[KV,Ja,Jb,Jz,Jc],[XE,Ja,Jb,Jz,Jc],[JC,Jd,Js,Ja,Jb,Jc],[JC,Xb,Ja,Jb,Jc,Jf],[JC,Ja,Jb,Jz,Jc,Jf],[XP,Ja,Jb,Jz,Jc,Jf],[QL,Jd,Ja,Jb,Jc,Jf],[JO,Ja,Jz,Jc,Jf],[X7,Ja,Jb,Jz,Jc,Jf],[Jd,YH,Ja,Jb,Jc,Jf],[Jd,Ja,Jb,Jc,VI,Jf],[Jd,Ja,Jb,JM,Ji,Jf],[Xb,Ja,Jb,Jc,Jf],[Xe,Ja,Jb,Jz,Jc,Jf],[Ja,Jb,Jz,Jc,JM,Jf],[Ja,Jz,Jc,Ji,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 9) (nx := s23_x_4) (decHints s23_P 63 [0x16200b1401b1043b,0x4020a20121219208,0x018205a107620102,0x2102751020512101,16]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 17 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[KV,Jd,Ja,Jb,Jc],[JC,Jd,Ja,Jb,Jc,Jf],[JO,Jd,Ja,Jb,Jc,Jf],[Jd,Js,Ja,Jb,Jc],[Jd,Ja,Jb,Jq,Jc,Jf],[Jd,Ja,Jb,Jc,JM,Jf],[Jd,Ja,Jb,Jc,Ji,Jf],[Ja,Jb,Jz,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 17) (nx := s23_x_5) (decHints s23_P 95 [0x209b0b14306101bb,0x52018b2027139130,0x2302073101030240,0x304b1315b0120a21,0x27b14b206b210312,0x5b13b2ab50102103,0x00801b216b02b609]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 8 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 8) (nx := s23_x_6) (decHints s23_P 18 [0x0417069180b0a2b5,65819]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 1 = s23_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 0x000f767a000f767a
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (65535,6,[2,3,0,1],false) := mkSlice (w := 0) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (252645135,6,[0,1,4,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (67372036,3,[3,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(65535,6,[2,3,0,1],false),(16711935,6,[0,1,4,2],false),(252645135,6,[0,1,4,3],false),(67372036,3,[3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_s_0,s24_s_1,s24_s_2,s24_s_3,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,9,10,12,13,14,16,17,18,19],[0,2,7,8,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,512,1024,4096,8192,16384,65536,131072,262144,524288]
def s24_QM : List Nat := [1,4,128,256,2048,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3,4]]
def s24_d_7 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 9 [807469588]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_7 : 1 = s24_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def stop_T : Nat := 0x111fbb1f323cb23c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,15,31),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[0,3,5,2,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,9,[0,2,3,4,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,9,[5,0,1,4,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,9,[3,5,1,2,4],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,2,4,5,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,0,5,1,4],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,0,2,3,1],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,8,[3,5,1,2],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2863311530,7,[2,3,4,1],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16557098929935,7,[5,0,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4294901760,6,[0,2,3,1],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1095216660735,6,[5,0,1,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56294136361779,6,[3,2,5,0],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119077928960,6,[5,0,1,2],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (723401728380766730,6,[5,1,4,3],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,5,1,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085086035472220160,6,[5,0,1,3],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2459565876494606882,6,[3,2,4,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,3,5,0],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (43690,6,[2,3,1],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681743360,5,[1,2,0,3],true) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (65280,4,[0,2,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16492674420480,4,[0,5,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (5519032976645,3,[5,1,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (264913582817280,3,[1,0,3],true) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (361695345157406720,3,[5,1,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (720586935663331840,3,[4,1,5],true) := mkSlice (w := 9) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1080880403243335680,3,[4,1,0],true) := mkSlice (w := 40) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2459565875921944576,3,[4,2,3],true) := mkSlice (w := 33) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (9838263503687778304,3,[4,2,3],true) := mkSlice (w := 35) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (17294086451893370880,3,[4,1,0],true) := mkSlice (w := 44) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (85,3,[1,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (170,3,[1,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2570,3,[1,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (34952,3,[2,3],true) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (5570560,3,[1,2],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (168427520,3,[1,3],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (146028888098,3,[2,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (9570149210390528,3,[2,5],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (144678138062962688,3,[3,5],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (216172782164115456,3,[0,5],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[0,3,5,2,1],false),(4294967295,9,[0,2,3,4,1],false),(1085102592571150095,9,[5,0,1,4,3],false),(12297829382473034410,9,[3,5,1,2,4],false),(3689348814741910323,8,[3,2,4,5,0],false),(18374966859414961920,8,[2,0,5,1,4],false),(18446462603027742720,8,[5,0,2,3,1],false),(187647121205930,8,[3,5,1,2],false),(2863311530,7,[2,3,4,1],false),(16557098929935,7,[5,0,1,3],false),(4294901760,6,[0,2,3,1],false),(1095216660735,6,[5,0,1,2],false),(56294136361779,6,[3,2,5,0],false),(71776119077928960,6,[5,0,1,2],false),(723401728380766730,6,[5,1,4,3],false),(1080880403494997760,6,[0,5,1,4],false),(1085086035472220160,6,[5,0,1,3],false),(2459565876494606882,6,[3,2,4,5],false),(3689292520605548544,6,[2,3,5,0],false),(43690,6,[2,3,1],false),(281470681743360,5,[1,2,0,3],true),(65280,4,[0,2,1],false),(16492674420480,4,[0,5,1],false),(5519032976645,3,[5,1,3],false),(264913582817280,3,[1,0,3],true),(361695345157406720,3,[5,1,3],false),(720586935663331840,3,[4,1,5],true),(1080880403243335680,3,[4,1,0],true),(2459565875921944576,3,[4,2,3],true),(9838263503687778304,3,[4,2,3],true),(17294086451893370880,3,[4,1,0],true),(85,3,[1,2],false),(170,3,[1,2],false),(2570,3,[1,3],false),(34952,3,[2,3],true),(5570560,3,[1,2],false),(168427520,3,[1,3],false),(146028888098,3,[2,5],false),(9570149210390528,3,[2,5],false),(144678138062962688,3,[3,5],false),(216172782164115456,3,[0,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,stop_s_29,stop_s_30,stop_s_31,stop_s_32,stop_s_33,stop_s_34,stop_s_35,stop_s_36,stop_s_37,stop_s_38,stop_s_39,stop_s_40,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(35,[]),(40,[]),(34,[]),(36,[]),(37,[]),(19,[]),(30,[]),(15,[]),(13,[]),(20,[]),(18,[]),(21,[]),(39,[]),(5,[]),(17,[]),(2,[(1,0,2)]),(8,[(1,0,1)]),(26,[]),(7,[(1,0,3)]),(4,[]),(7,[]),(5,[(1,2,3)]),(8,[(3,0,3)]),(19,[(3,1,2)]),(6,[]),(22,[]),(4,[(1,1,3)]),(9,[]),(23,[]),(32,[]),(5,[(1,0,2)]),(5,[(1,2,3),(1,0,2)]),(2,[(0,1,4)]),(11,[]),(5,[(2,1,4)]),(7,[(1,2,3)]),(27,[]),(14,[]),(2,[(3,3,4),(1,0,2)]),(7,[(1,0,2)]),(2,[(3,3,4)]),(29,[]),(0,[(1,2,4),(2,5,3)]),(2,[]),(24,[]),(38,[]),(12,[]),(1,[]),(2,[(3,2,4)]),(2,[(0,1,4),(1,0,2)]),(33,[]),(1,[(2,2,3)]),(16,[]),(7,[(2,0,3)]),(1,[(1,1,2)]),(5,[(2,1,3)]),(1,[(1,1,4)]),(31,[]),(2,[(2,1,2)]),(7,[(1,1,3),(1,0,3),(1,1,2),(0,5,6)]),(5,[(1,1,3)]),(7,[(2,0,2)]),(4,[(3,1,3)]),(28,[]),(2,[(3,0,1)]),(5,[(2,1,2)]),(7,[(1,0,3),(1,1,2),(0,4,5)]),(5,[(0,1,4)]),(2,[(3,0,4)]),(5,[(1,0,2),(2,5,4)]),(10,[]),(1,[(2,2,4)]),(1,[(2,2,3),(3,5,4)]),(2,[(2,1,3)]),(1,[(1,2,4)]),(5,[(1,2,3),(0,5,1)]),(1,[(0,2,4)]),(7,[(1,0,3),(1,1,3)]),(1,[(3,1,4)]),(2,[(1,0,2),(0,5,1)]),(1,[(2,2,3),(1,1,2)]),(5,[(1,0,2),(1,2,3),(0,6,1)]),(2,[(0,1,4),(1,5,2)]),(1,[(1,1,2),(0,5,0)]),(2,[(0,1,4),(2,5,3)]),(2,[(1,0,2),(0,5,4)]),(0,[(1,2,4)]),(1,[(2,2,4),(1,5,1)]),(1,[(3,1,2)]),(5,[(2,1,2),(1,0,2)]),(0,[(1,2,3)]),(1,[(0,0,2)]),(7,[(1,1,2),(2,4,3)]),(2,[(3,3,4),(3,5,1)]),(1,[(0,2,4),(1,5,1)]),(2,[(2,1,3),(1,0,2)]),(5,[(1,0,2),(2,5,3)]),(1,[(0,0,2),(3,5,4)]),(2,[(2,1,2),(0,1,4)]),(2,[(0,1,2)]),(2,[(2,0,3)]),(1,[(2,1,4)]),(1,[(2,2,3),(1,1,4)]),(0,[(1,3,4)]),(1,[(3,2,4)]),(2,[(0,2,4)]),(2,[(2,1,3),(2,1,2)]),(0,[]),(0,[(1,2,4),(1,5,3)]),(2,[(3,3,4),(3,5,0)]),(0,[(1,1,2),(0,5,0)]),(0,[(1,1,3),(0,5,0)]),(5,[(2,1,4),(1,0,2)]),(2,[(1,0,2),(2,5,3)]),(0,[(1,1,3),(1,2,3)]),(0,[(1,2,4),(1,2,3)]),(1,[(0,0,2),(2,5,3)]),(7,[(2,0,2),(1,4,3)]),(1,[(0,0,2),(1,5,1),(2,5,3)]),(2,[(3,0,4),(1,0,2)]),(1,[(2,2,3),(3,1,2)]),(1,[(2,2,3),(3,1,4)]),(2,[(0,1,4),(1,0,2),(0,6,4)]),(1,[(0,0,2),(1,1,2),(3,5,4)]),(1,[(0,0,2),(1,5,4)]),(2,[(3,0,2)]),(1,[(3,2,4),(3,5,0)]),(2,[(0,0,1),(1,0,2)]),(2,[(0,1,4),(1,5,0)]),(2,[(2,1,2),(2,5,0)]),(0,[(2,1,3),(1,2,4)]),(2,[(2,0,2)]),(0,[(1,1,2),(0,5,0),(1,6,3)]),(0,[(1,1,3)]),(7,[(1,0,3),(1,1,2),(1,1,3)]),(7,[(2,2,3)]),(1,[(3,1,4),(0,0,2)]),(2,[(0,1,4),(2,5,0)]),(5,[(1,0,2),(0,5,1)]),(1,[(0,0,2),(1,5,4),(2,5,3)]),(5,[(1,1,3),(1,2,3)]),(1,[(3,3,4)]),(2,[(0,0,1)]),(1,[(0,0,2),(1,5,1)]),(5,[(2,1,3),(1,0,2)]),(1,[(2,1,3)]),(2,[(0,1,4),(2,5,2)]),(1,[(3,1,4),(3,5,0)]),(0,[(2,1,3)]),(0,[(1,1,3),(2,5,2)]),(1,[(3,2,4),(1,5,1)]),(0,[(1,1,2)]),(0,[(1,2,3),(1,1,3),(1,2,4),(0,6,7)]),(0,[(1,1,3),(1,2,4),(1,2,3)]),(7,[(1,0,3),(1,1,2)]),(0,[(2,1,4)]),(0,[(1,2,4),(0,5,1)]),(2,[(2,0,3),(1,0,2)]),(2,[(0,1,4),(0,0,1)]),(1,[(3,2,4),(0,0,2)]),(5,[(1,1,2)]),(2,[(1,0,2),(0,1,4),(1,6,2)]),(1,[(0,0,2),(1,1,2)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2),(1,1,2),(2,5,3)]),(0,[(1,1,4)]),(2,[(3,0,4),(2,5,2)]),(1,[(2,1,3),(3,5,2)]),(0,[(2,1,2),(1,2,4)]),(1,[(0,1,2)]),(1,[(3,1,4),(2,5,2),(3,6,0)]),(0,[(1,1,2),(0,5,0),(1,6,4)]),(0,[(1,1,3),(0,5,0),(1,6,4)]),(0,[(1,1,3),(1,2,4),(0,5,6)]),(0,[(1,2,4),(2,1,2),(1,6,3)]),(0,[(1,2,4),(1,1,3),(0,6,0)]),(0,[(1,1,3),(1,2,4)]),(0,[(1,2,3),(2,1,4),(1,6,3)]),(0,[(2,1,4),(1,2,3)]),(0,[(0,1,4),(1,2,3)]),(0,[(0,1,4),(1,5,2)]),(0,[(1,2,3),(0,1,4),(1,6,3)]),(2,[(3,0,4),(2,1,3)]),(1,[(0,0,2),(0,2,4),(1,6,1)]),(1,[(0,0,2),(0,2,4)]),(1,[(3,1,4),(0,0,2),(1,5,6)]),(1,[(1,1,4),(0,0,2),(2,6,3)]),(7,[(1,0,1),(1,4,3)]),(1,[(0,0,2),(1,1,2),(3,5,4),(1,7,1)]),(1,[(0,0,2),(3,5,4),(1,6,1)]),(1,[(0,0,2),(1,5,4),(1,1,2)]),(2,[(3,0,1),(1,0,2)]),(0,[(1,2,4),(2,5,1)]),(1,[(2,2,3),(0,0,2)]),(0,[(1,2,3),(3,1,4),(3,6,0)]),(5,[(2,1,3),(1,5,0)]),(0,[(1,2,3),(2,5,4)]),(0,[(1,1,2),(0,5,0),(3,6,4)]),(0,[(1,1,3),(0,5,0),(3,6,4)]),(0,[(2,1,2)]),(2,[(0,0,4)]),(2,[(3,0,4),(2,0,2)]),(1,[(2,1,3),(1,1,4)]),(1,[(1,1,2),(1,1,4)]),(0,[(1,1,3),(0,5,0),(3,6,4),(1,7,2)]),(0,[(3,2,4),(1,1,3),(0,6,0)]),(2,[(0,0,4),(1,0,2)]),(1,[(2,2,3),(3,5,4),(2,0,6)]),(1,[(3,3,4),(1,1,2)]),(2,[(1,0,2),(3,0,4),(3,6,1)]),(1,[(0,2,4),(1,1,2)]),(2,[(3,2,4),(1,0,2)]),(1,[(1,1,2),(0,5,4)]),(1,[(2,2,3),(3,5,1)]),(0,[(3,3,4),(1,1,2),(0,6,0)]),(1,[(3,1,4),(2,5,2)]),(0,[(1,3,4),(1,1,2),(0,6,0)]),(0,[(2,1,2),(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(1,[(2,1,3),(1,1,2)]),(1,[(1,2,4),(2,5,1)]),(0,[(2,1,2),(1,5,4)]),(0,[(2,1,4),(1,5,2)]),(0,[(2,1,4),(1,5,3)]),(0,[(3,1,4),(1,5,2)]),(0,[(0,1,4),(1,5,3)]),(7,[(0,0,2)]),(0,[(0,1,4)]),(0,[(3,2,4)]),(0,[(3,2,4),(1,5,3)]),(2,[(0,1,4),(0,0,1),(1,0,2)]),(3,[(1,1,2),(2,5,0),(1,6,3)]),(1,[(0,0,2),(3,2,4),(1,6,1)]),(2,[(0,1,4),(0,2,4)]),(1,[(0,0,2),(3,1,4),(2,6,2)]),(1,[(0,0,2),(3,1,4),(3,5,6)]),(0,[(3,3,4),(1,5,2)]),(1,[(2,2,3),(0,0,2),(1,1,4)]),(1,[(0,0,2),(1,1,4),(3,5,6)]),(0,[(0,0,1),(1,3,4),(3,5,6)]),(1,[(0,0,2),(2,5,3),(3,6,4)]),(1,[(3,2,4),(0,0,2),(2,6,3)]),(1,[(3,2,4),(0,0,2),(1,6,1)]),(9,[(0,1,3)]),(2,[(0,1,4),(2,5,0),(1,6,2)]),(25,[]),(1,[(3,1,4),(0,0,2),(1,6,1)]),(1,[(0,0,2),(3,5,4),(1,5,1)]),(5,[(1,1,3),(1,0,2)]),(0,[(3,1,4),(1,2,3)]),(5,[(1,1,3),(1,2,3),(1,0,2)]),(2,[(3,0,4),(1,5,2)]),(2,[(3,0,4),(3,5,1)]),(2,[(3,0,2),(3,5,1)]),(0,[(2,1,2),(1,5,3)]),(1,[(3,1,2),(0,0,2)]),(1,[(0,0,2),(1,1,2),(0,6,4)]),(7,[(3,0,3)]),(0,[(3,1,4),(3,5,0)]),(0,[(3,3,4)]),(1,[(1,2,4),(0,5,0)]),(0,[(1,1,4),(1,2,3)]),(2,[(0,1,2),(1,5,0)]),(1,[(0,0,2),(1,5,1),(2,5,3),(3,7,4)]),(0,[(1,1,2),(2,5,3)]),(0,[(1,1,2),(2,5,4)]),(0,[(1,1,2),(2,5,4),(1,6,3)]),(2,[(2,0,3),(3,5,1)]),(2,[(0,0,1),(1,5,2)]),(1,[(2,1,3),(1,1,2),(1,1,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,4),(1,5,1),(0,0,6)]),(3,[(1,1,2),(2,5,0),(2,0,1),(1,7,3)]),(1,[(3,2,4),(3,1,4)]),(0,[(1,2,4),(2,5,3),(2,5,1)]),(1,[(3,1,4),(3,2,4),(3,6,0)]),(1,[(3,1,4),(0,2,4)]),(0,[(1,2,4),(0,5,1),(2,5,3)]),(1,[(3,1,4),(2,2,3),(3,6,4)]),(1,[(3,1,4),(2,2,3),(3,6,4),(2,0,7)]),(0,[(1,2,4),(2,5,3),(3,6,1)]),(1,[(3,1,4),(3,2,4),(1,6,1)]),(0,[(1,2,4),(2,5,3),(1,6,1)]),(1,[(3,1,4),(1,5,2),(0,0,6)]),(1,[(3,2,4),(3,1,2)]),(1,[(3,1,2),(2,2,3),(3,6,4)]),(0,[(3,1,3),(1,2,4)]),(0,[(3,1,3),(1,2,4),(1,2,3)]),(1,[(3,1,4),(1,1,2)]),(0,[(1,1,4),(2,5,2)]),(2,[(0,0,1),(1,2,4)]),(0,[(1,1,4),(2,5,3)]),(1,[(3,1,2),(3,5,4)]),(0,[(3,3,4),(1,1,2)]),(1,[(3,1,4),(0,2,4),(1,6,1)]),(0,[(1,1,3),(2,5,4)]),(2,[(3,0,1),(0,1,4)]),(1,[(3,3,4),(3,1,4)]),(0,[(1,2,3),(1,5,1),(0,0,6)]),(0,[(1,2,3),(1,5,1)]),(0,[(2,1,3),(1,5,2)]),(0,[(2,1,3),(1,5,4)]),(2,[(2,1,3),(0,1,4)]),(1,[(2,0,3),(1,1,2),(0,6,4)]),(7,[(3,0,2),(1,4,3)]),(0,[(3,1,4),(1,5,3)]),(7,[(3,0,2)]),(7,[(2,2,3),(1,4,1)]),(0,[(1,3,4),(1,1,2)]),(1,[(3,1,4),(3,5,2)]),(1,[(3,1,4),(0,5,2)]),(1,[(2,1,3),(0,0,2)]),(1,[(2,1,4),(0,0,2)]),(1,[(2,1,4),(0,0,2),(1,5,6)]),(1,[(2,1,3),(0,0,2),(1,1,4)]),(1,[(2,1,3),(0,0,2),(1,1,2)]),(1,[(3,1,4),(0,0,2),(1,1,2)]),(1,[(1,1,2),(3,1,4),(0,0,2),(1,6,7)]),(1,[(2,1,3),(0,0,2),(1,1,2),(1,1,4)]),(1,[(0,0,2),(1,1,2),(1,1,4)]),(1,[(3,3,4),(0,0,2)]),(1,[(3,3,4),(3,1,4),(0,0,2)]),(1,[(3,2,4),(3,1,4),(0,0,2)]),(1,[(3,1,4),(0,0,2),(0,2,4)]),(1,[(2,2,3),(3,1,4),(0,0,2)]),(3,[(1,1,2),(2,5,3),(2,6,0)]),(1,[(3,1,4),(0,0,2),(3,2,4),(1,7,1)]),(1,[(3,1,4),(0,0,2),(0,2,4),(1,7,1)]),(2,[(0,1,4),(0,0,1),(1,6,2)]),(1,[(0,0,2),(3,1,2),(3,6,4)]),(1,[(3,3,4),(0,0,2),(1,1,2)]),(0,[(1,2,4),(1,5,1)]),(0,[(1,1,3),(0,0,1),(1,2,4),(3,6,7)]),(3,[(1,0,3),(1,1,2),(1,1,3),(2,6,0)]),(3,[(1,0,3),(1,1,2),(2,6,0)]),(1,[(0,0,2),(3,1,4),(0,6,2)]),(1,[(0,0,2),(2,5,3),(3,6,1)]),(1,[(3,1,4),(0,0,2),(2,6,3)]),(1,[(0,0,2),(1,1,2),(2,5,3),(3,7,4)]),(1,[(0,0,2),(2,5,3),(1,1,4),(3,6,7)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,2),(1,5,1),(3,2,4),(1,7,1)]),(0,[(1,1,3),(1,2,3),(0,0,1),(1,2,4),(3,7,8)]),(2,[(0,1,4),(1,5,0),(3,2,6)]),(0,[(1,2,3),(2,5,1)]),(1,[(0,0,2),(1,5,1),(0,4,6)]),(1,[(0,0,2),(1,5,4),(2,5,3),(3,7,1)]),(1,[(3,1,4),(1,5,2)]),(2,[(0,0,1),(2,1,2)]),(3,[(1,0,3),(1,1,2),(2,6,3)]),(0,[(3,1,4)]),(0,[(2,0,3),(1,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,9,12,13,15,18,19,20,21,25,28,29,32,33,34,35,36,40,41,43,44,45,47,48,49,50,51,52,56,60],[0,1,6,7,8,10,11,14,16,17,22,23,24,26,27,30,31,37,38,39,42,46,53,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,512,4096,8192,32768,262144,524288,1048576,2097152,33554432,268435456,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,2,64,128,256,1024,2048,16384,65536,131072,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648,137438953472,274877906944,549755813888,4398046511104,70368744177664,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 352 352 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,6,5,12,8,9,7,11,10,14,17,29],[16,13,41,23,21,45,18,25,36,44,28,15,50,22,19,26],[63,20,57,34,37,52,24,33,70,32,55,35,38,39,27,65],[30,31,48,60,40,49,53,79,56,61,85,68,47,62,71,352],[67,78,76,77,92,51,74,82,84,42,43,117,46,72,359,54],[58,88,353,146,358,66,124,135,372,64,69,80,1003,75,104,137],[166,245,361,370,87,94,98,112,128,154,306,357,360,371,373,374],[440,93,113,129,163,355,375,384,386,59,91,97,102,121,138,356],[362,368,369,380,381,383,390,394,399,413,439,81,251,376,378,379],[385,387,391,395,404,414,417,418,421,438,442,444,454,509,96,120],[366,367,377,388,401,405,408,411,416,420,433,434,441,459,460,463],[469,477,488,512,513,73,89,95,99,105,108,119,354,389,392,400],[402,406,407,409,410,415,432,437,468,470,471,481,486,494,500,502],[511,83,134,139,144,212,252,364,382,397,398,403,412,419,422,423],[426,427,428,429,435,436,443,445,446,447,452,455,461,462,464,465],[472,475,476,478,480,485,489,490,491,508,516,560,561,581,116,126],[155,156,226,363,365,393,424,430,431,456,457]]
def stop_d_3 : List (List Nat) := [[Jp,Jy,YP,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Jp,XO,Kr,Jr,Jg],[Jp,Jd,Jy,JF,Jg],[Jp,Jy,YP,Jb,Je],[Jp,Jy,Kr,Ji,Jg],[Jp,Kr,0xf0fef0fef0fcf0fc,Jr,Je],[XY,Q5,Jr,Jc,Je],[Jj,Kb,JF,Jf,Jg],[Ja,Q5,Jr,Jc,Jg],[Q5,Kr,Jr,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 5 [0x0701df440f40f71f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[QI,KC,JY,Jb,Jc,Jh],[KH,Jd,Ja,Jb,Jc,JW],[Jp,XO,Kr,Jb,Jr,Je],[Jp,XY,Kr,Jr,Jc,Je],[Jp,Jo,Ky,Ja,Jr,Jc],[Jp,Jj,Jd,Ja,JF,Jg],[Jp,Ky,Ja,Jy,Ji,Jg],[Jp,Ky,Jy,Jb,Ji,Jh],[Jp,Jd,Jy,Jb,JF,Je],[Jp,Jd,Jy,Ji,Jh,Jg],[Jp,Ja,Kr,Jr,Jc,Jg],[Jp,Jy,Kr,Jb,Jc,Jg],[Jp,Jy,Kr,Jb,Ji,Je],[Jp,Kr,Jr,Jc,Jg],[Ko,Jo,Jd,Ja,Jc,Jg],[Ko,Jd,Ja,Ji,Jh,Jg],[Ko,Jd,Ja,Ji,Jg],[Vl,Jj,Jd,Ja,JF,Jg],[JG,Jj,Jd,Ja,JF,Jg],[JE,QU,Jd,Ja,Ji,Je],[JE,Jj,Jd,Ja,JF,Jg],[X1,Jd,Ja,Jc,JW,Jg],[Jo,Q0,Jd,Ja,Jc,Jg],[Jo,Jd,Ja,Jc,JW,Jg],[Jn,Jj,Ja,JF,Jf,Jg],[Kg,Jj,Jd,JF,Jf,Jg],[Jj,Vy,Ja,JF,Jf,Jg],[Jj,KL,Ja,Ji,Jf,Qh],[Jj,Jv,Ja,JF,Jf,Jg],[Jj,JB,Ja,JF,Jf,Jg],[Jj,Jd,Ja,Zg,Jf,Qh],[Jj,Jd,Ja,Ji,JW,Jg],[Jj,Jd,Jy,JF,Jf,Jg],[Jj,Kb,Ji,Jf,Jh,Jg],[Jv,Jd,Ja,Ji,JI,Jg],[Jd,Ja,Jr,Jc,JW,Jg],[Jd,Ja,Ji,Zn,Jg],[Jd,Ja,Ji,JW,Zs,Je],[Jd,Ja,Ji,JW,Jh,Jg],[Jd,Ja,Ji,JW,Jg],[Jd,Kb,Jc,JF,Jf,Jg],[Ja,Q5,Jb,Jr,Jc,Je],[Xj,JY,Jb,Jc,Je,Jh],[JY,Jb,Jc,Xv,Je,Jh],[Q5,Kr,Jb,Jr,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 47 [0xc0b003f40f44f72f,0x0df71f71fa3f71f1,0x70dfa3f18f489f67,0xbcb0df0b3030b036,0x0391f4b71f1c91f0,0x91f1013135313cb1,459231]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 45 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[J3,Jk,Jd,Ja,Ji,Jg],[QI,KC,Ja,JY,Jb,Jc,Je],[QI,JA,JY,Jb,Jc,Jf,Jh],[Vj,Jk,Jd,Ja,Ji,Je],[KH,Jp,Jd,Ja,Jb,Jc,Jh],[Jp,Jo,Jd,Ja,Jr,Jc,Je],[Jp,Jo,Jd,Ja,Jc,Jh,Jg],[Jp,Jn,Ja,Ji,Je,Jg],[Jp,Jn,Jy,Jb,Ji,Je],[Jp,Jj,Jd,Ja,Jb,JF,Je],[Jp,Jj,Jd,Ja,Ji,Jh,Jg],[Jp,Ky,Ja,Jy,Jb,Jc,Jg],[Jp,Ky,Ja,Jy,Jb,Ji,Je],[Jp,Ky,Ja,Jb,Jr,Jc,Jh],[Jp,Ky,Ja,Jb,Jc,Vg],[Jp,Ky,Ja,Jb,Jc,K7],[Jp,Ky,Ja,Jr,Jc,Jg],[Jp,Ky,Jy,Jb,Jc,Jh],[Jp,Jd,Ja,Jy,Ji,Je,Jg],[Jp,Jd,Ja,Jr,Jc,Jh,Jg],[Jp,Jd,Ja,Ji,Jh,Jg],[Jp,Jd,Jy,Jb,Jc,Jh,Jg],[Jp,Jd,Jy,Jb,Ji,Je,Jh],[Jp,Ja,Kr,Jb,Jr,Jc,Je],[Jp,Jy,Kr,Jb,Jc,Je],[Jp,Kr,Jb,Jr,Jc,Je],[Ko,Jo,Jd,Ja,Jb,Jc,Je],[Ko,Jd,Ja,Jb,Jc,Kn],[Ko,Jd,Ja,Jb,Jc,Kn,Jh],[Ko,Jd,Ja,Jb,Jc,Jh,Jg],[Ko,Jd,Ja,Jb,Jc,Jg],[Ko,Jd,Ja,Jb,Ji,Je],[Ko,Jd,Ja,Jb,Ji,Je,Jh],[KC,Ja,VB,JY,Jb,Je],[KC,JY,Jb,Jc,Je,Jh],[KO,Jd,Kb,Jb,Jc,Jh],[KI,Ja,VB,Kt,Jb,Je],[KI,Kt,Jb,Jc,Je,Jh],[Jl,Jo,Jd,Ja,Jc,Kv,Je],[Jl,Jd,Ja,JL,Ji,Jh,Jg],[Jl,Jd,Ja,Jc,JF,Jh,Jg],[Jl,Jd,Ja,Jc,JF,Jg],[Jl,Jd,Ja,Jc,Kv,Jh,Jg],[KW,Ya,Jd,Ja,Jb,Jc,Je],[KW,Jd,Ja,Xg,Jb,Jc,Je],[KD,Vo,Jd,Ja,Jb,Je],[KD,Jd,Ja,Ji,Jh,Jg],[Qk,Jd,Ja,Ji,Je,Jw],[Qk,Jd,Ja,Ji,Jh,Jg],[Jk,Jo,Jv,Jd,Ja,Jc,Jg],[Jk,Jo,Jd,Ja,Jc,JI,Jg],[Jk,Jv,Jd,Ja,Ji,Jh,Jg],[Jk,Jv,Jd,Ja,Ji,Jg],[Jk,KY,Ja,Ji,Je,Jg],[Jk,Jd,Ja,KF,Ji,Je],[Jk,Jd,Ja,Ji,KG,Jg],[Jk,Jd,Jy,Jb,Jc,Jh,Jg],[Vl,Jj,Jd,Ja,Jb,JF,Je],[Vl,Jd,Ja,Jc,JF,Jg],[JG,JX,Jd,Ja,Jb,Ji,Je],[JG,Jj,Jd,Ja,Jb,JF,Je],[JG,Jj,Jd,Ja,Ji,Jh,Jg],[JG,Jd,Ja,Jc,JF,Jg],[JE,JU,Jd,Jc,Ji,Jh],[JE,QU,Jd,Ja,Jb,Jc,Je],[JE,Jj,Jd,Ja,Ji,Je,Jw],[JE,Jj,Jd,Ja,Ji,Jh,Jg],[JE,Jd,Ja,Jc,JF,Jg],[JE,Jd,Kb,Jb,Jc,Jh],[Vn,Jj,Qs,Ja,Jb,Jf,Je],[JQ,Jj,KL,Ja,Jb,Jf,Kf],[JQ,Jj,Jv,Ja,Jb,Jf,Jg],[JQ,Jj,JB,Ja,Jb,Jf,Jh],[Vo,Jd,Ja,Jb,0xffff00ffffff33cc,Je],[Jx,Jd,Ja,Jb,JW,Je],[Jx,Jd,Ja,Jb,JW,Je,Jh],[X1,Jd,Ja,Jb,Jc,JW,Je],[VV,Jj,KL,Ja,Jb,Jc,Jf],[Jo,Jj,JD,Ja,Jb,Jc,Je],[Jo,Jj,Jv,Ja,Jc,Jf,Jg],[Jo,Jj,Jd,Ja,QB,Jf,Je],[Jo,Jj,Jd,Ja,Kv,Jf,Je],[Jo,Q0,Jd,Ja,Jb,Jc,Je],[Jo,JD,Jd,Ja,Jc,Jh,Jg],[Jo,Jd,Ja,Jb,Jc,JW,Je],[Jo,Jd,Ja,Jc,JI,Jg],[Jn,JX,Ja,Jb,Ji,Jf,Je],[Jn,Jj,Ja,Jb,JF,Jf,Je],[Jn,Jj,Ja,Ji,Jf,Jh,Jg],[Jn,Jd,Ja,Jc,JF,Jf,Jg],[Jn,Ja,Jb,Jc,VK,Je],[JU,Jd,Ja,Jc,JF,Jf,Jg],[0x363c363c363c363c,Jd,Jb,Jc,Jf,Je],[Kg,Jj,Jd,Jb,JF,Jf,Je],[Kg,Jj,Jd,Ji,Jf,Jh,Jg],[Kg,Jd,Jr,Jc,Jf,Jh,Jg],[Yi,Jd,Ja,Ji,Je],[QT,JY,Jb,Jc,Jf,Je,Jh],[JX,Jd,Ja,Ji,Jf,Jh,Jg],[QU,Jd,Ja,Ji,Jf,Je,Jg],[QY,Jd,Ja,Ji,Jf,Jh,Jg],[Jj,Vy,Ja,Jb,JF,Jf,Je],[Jj,JD,Ja,Jb,Jc,Je,Jw],[Jj,JD,Ja,Jb,Jc,Jh,Jg],[Jj,KL,Ja,Jb,Jc,Jf,Qh],[Jj,KL,Ja,Jb,Ji,Jf,Kf],[Jj,Jv,Ja,Jb,QB,Jf,Je],[Jj,Jv,Ja,Jb,JF,Jf,Je],[Jj,Jv,Ja,Ji,Jf,Jh,Jg],[Jj,Jv,Ja,Ji,Jf,Jg],[Jj,JB,Ja,Ji,Jf,Je,Jw],[Jj,JB,Ja,Ji,Jf,Jh,Jg],[Jj,Jd,Ja,Jb,Jc,JW,Jg],[Jj,Jd,Ja,Jb,Jc,Zo,Je],[Jj,Jd,Ja,Jb,Zg,Jf,Kf],[Jj,Jd,Ja,Jb,Ji,JW,Je],[Jj,Jd,Ja,JF,Jf,Jh,Jg],[Jj,Jd,Ja,JF,Jf,Jg],[Jj,Jd,Ja,Kv,Jf,Jh,Jg],[Jj,Jd,Ja,Ji,Jf,Je,Qh],[Jj,Jd,Ja,Ji,Jf,Kf,Jg],[Jj,Jd,Ja,Ji,Jf,Kf,Qh],[Jj,Jd,Jy,Jb,JF,Jf,Je],[Jj,Jd,Jy,Ji,Jf,Jh,Jg],[Jj,Yz,Ja,Jb,Jf,Je],[Jj,Ja,Kb,Ji,Jf,Je,Jg],[Jj,Kb,Jb,Jc,Jf,Jh,Jg],[V9,JB,Ja,Jb,Jc,Jf,Je],[V9,Jd,Ja,Ji,Jf,Je,Jg],[Vy,Jd,Ja,Jc,JF,Jf,Jg],[JA,Ja,Xj,Jb,Jc,Je],[JA,Ja,Jb,Jc,Xv,Je],[JA,Ja,Jb,Jc,Xv,Je,Jh],[Q0,Jd,Ja,Jb,Jc,Jh,Jg],[JD,Jd,Ja,Ji,Jh,Jg],[Jv,Jd,Ja,Jb,Jc,JI,Kn],[Jv,Jd,Ja,Jb,Jc,JI,Jg],[Jv,Jd,Ja,Jb,Ji,JI,Je],[Jv,Jd,Ja,Jc,JF,Jf,Jg],[Jv,Ja,Jr,Jc,Jf,Jg],[JB,Jd,Ja,Jb,Jc,JI,Jh],[JB,Jd,Ja,Jc,JF,Jf,Jg],[JB,Ja,Jr,Jc,Jf,Jh],[JB,Jy,Jb,Jc,Jf,Jh],[KY,Ja,Jb,Jc,J4,Je],[JJ,Ja,YQ,Jb,Jc,Je],[Jd,Ja,VA,Jb,Jc,J4,Je],[Jd,Ja,Xg,Jr,Jc,Jf,Jg],[Jd,Ja,Jy,Jb,Jc,J4,Je],[Jd,Ja,Jy,Jb,Jc,VK,Je],[Jd,Ja,0xf00ff00ff30cf30c,Jb,Jf,Je],[Jd,Ja,Jb,Jr,Jc,JW,Je],[Jd,Ja,Jb,JL,0xffff00ffffcc33cc,Je],[Jd,Ja,Jb,Jc,Zn,Jg],[Jd,Ja,Jb,Jc,0xffff00fffcfc0cfc,Je],[Jd,Ja,Jb,Jc,JW,Zs,Je],[Jd,Ja,Jb,Jc,JW,Jh,Jg],[Jd,Ja,Jb,Jc,JW,Jg],[Jd,Ja,Jb,Jc,Zo,Je],[Jd,Ja,Jb,Ji,JW,Je],[Jd,Ja,Jb,Ji,JW,Je,Jh],[Jd,Ja,Y1,Jc,Jf,Jg],[Jd,Ja,Jc,Zh,Jf,Jg],[Jd,Ja,Ji,JI,Jh,Jg],[Jd,Ja,Ji,JI,Jg],[Jd,Ja,Ji,J4,Jh,Jg],[Jd,Jy,Jr,Jc,Jf,Jh,Jg],[Jd,Kb,Jc,Ji,Jf,Jh,Jg],[Ja,Xj,JY,Jb,Jc,Je],[Ja,YQ,Kt,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 45) (nx := stop_x_5) (decHints stop_P 553 [0x0f051c35350b5e9f,0x4f01c371f15440f4,0x703b410131c3b3f4,0xf1c0b03f13f1c0b0,0x9f89f03f03172fa4,0x670df91f3b331f1c,0x1f1c089f670df89f,0x1c3fb104b65f72f9,0x018b1310175fb4f3,0x0df13f72f31f372f,0x711df3670df89f67,0xf03408b708bcb56f,0x0b64fcb3756ffb66,0x466f300b64f30cb7,0x0140f0185fc4f010,0xf21047b021204201,0x3f1e3f1e3f14b189,0x30b535214b1e3f1e,0x86f5135135135101,0x0b10b343f1351313,0x305f353fb0b0d3f3,0xb01c79f501051070,0x174f3af0df053050,0x182f082f374f51eb,0x3f1953ab5382f5eb,0xd1f3030e31df23f2,0xb027c21d1f0b5eb1,0x3712520b505f8b10,0xfdb10be0df3b33f1,0x7741df0641df2c05,0xf43f35b3f343f43f,0x025f25f1325f7556,0xabfb376f01376f41,0x1dfd41df30340b30,0x4035f20b4b23f165,0xdf45fdb0df10b40b,0xf84f5b0b45f5cb70,0x005f5b030fb05f84,0x5f94f355f0fb05f3,0xf0d9f4351dfa4f06,0x84fe3f1ca4f4251d,0x03fe3f76fc3f182f,0xbd1f74f94f35f25f,0x3010cb0df1ab6d04,0xfc3f13f4bd9f45f1,0x55f4b55f7c3f7c72,0x5f10b10bd31df130,0xb31085f1016c0df3,0xb30b00b730b43f30,0x3f00bd3f0dc0dc30,0x8f30375fb84f10bd,0x7b50404094f10b13,0x0a51df10407b5720,0xcb165f0701df1eb4,0x8f13586f137171f0,0x3f75f1b3f7b4f8b2,0xf3175f328f131703,0xf0b35e3f05e3f1b4,0xb75150b3535d3f66,0xb3530b3510b364f0,0xf34b55f0fb035350,0x002425c3b4c4f038]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 170 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Ks,Jk,Jd,Ja,Jb,Jc,Jh],[KB,Jk,Jd,Ja,Ji,Je,Jg],[KB,Jj,JB,Ja,Jb,Jc,Jf,Je],[KB,Jj,Jd,Ja,Ji,Jf,Je,Jg],[KB,Jd,Ja,Jb,Jc,J4,Je],[KU,Jd,Ja,Jb,Jc,J4,Je],[J3,Jl,Jn,Ja,Jb,Jc,Jg],[J3,Jk,Jd,Ja,Jb,Jc,Jg],[J3,Jk,Jd,Ja,Jb,Ji,Je],[J3,Jd,Ja,Jb,Jc,JI,Je],[J3,Jd,Ja,Jc,Ji,Jf,Jg],[572697122,Jk,Jd,Ja,Jb,Jc,Kn],[Qi,Jd,Ja,Jb,Jc,JI,Je],[QH,Qp,Jd,Ja,Jb,Jc,Jf],[QH,J8,Ja,Jb,Jc,Jf,Jg],[VN,JA,Ja,Jb,Jc,Jf,Jh],[Jt,KD,Jd,Ja,Jb,Jc,Jh],[Jt,Jk,Jx,Jd,Ja,Jb,Jh],[Jt,Jk,Jo,Jd,Ja,Jb,Jc],[Jt,Jk,Jv,Ja,Jb,Jc,Jh],[Jt,Jk,Jd,Ja,Jb,Jc,JI,Jh],[Jt,Jk,Jd,Ja,Jb,Jc,Ke],[Jt,Jk,Jd,Ja,Jb,Jc,Kn],[Jt,Jk,Jd,Ja,Jb,Jc,Jw],[Jt,Jk,Jd,Ja,Jb,Ji,Jh],[Jt,Jk,Jd,Ja,Ji,Jg],[Jt,Ql,Jd,Ja,Jb,Jc,Jh],[Jt,JG,Jo,Jd,Ja,Jb,Jc],[Jt,JE,Jd,Ja,Jc,Ji,Jg],[Jt,Qp,Jd,Ja,Jb,Jc,Jf],[Jt,Jo,Jv,Ja,Jb,Jc,Jf],[Jt,J8,Ja,Jb,Jc,Jf,Jg],[Jt,JA,Ja,Jb,Jc,Jf,Jh],[Jt,JB,Ja,Jc,Ji,Jf,Jg],[Jt,Jd,Ja,Jb,Jc,JI,Jh],[Jt,Jd,Ja,Jb,Jc,QF,Jh],[Jt,Jd,Ja,Kc,Jc,Jf,Jg],[Jt,Jd,Ja,Kd,Jc,Jf,Jg],[J5,JA,JY,Jb,Jc,Jf,Je],[QI,JA,Ja,JY,Jb,Jc,Jf,Je],[QI,JA,Ja,Jb,Jc,Jf,Je],[4075877104,Jd,Ja,KM,Jc,Jf,Je],[Vj,Jk,Jd,Ja,Jb,Jc,Je],[Vj,Jd,Ja,Jc,Ji,Jf,Je],[Qj,Jl,Jd,Ja,Jb,Jc,Je],[Qj,Jk,Jd,Ja,Jb,Jc,Je],[Qj,Jd,Ja,Kc,Jc,Jf,Jg],[KH,Jp,Jd,Ja,Jb,Jc,Je],[KH,KW,Jd,Ja,Jb,Jc,Je],[KH,Jk,Jd,Ja,Jb,Jc,Je],[KH,Jj,Jd,Ja,Jb,Jc,Jf,Jh],[KH,Jd,Ja,Jr,Jc,Jf,Jg],[JK,Jl,JQ,Jd,Ja,Jb,Jh],[JK,Jl,Jo,Jd,Ja,Jb,Jc,Jh],[JK,Jo,Jv,Jd,Ja,Jb,Jc,Jf],[JK,Jd,Ja,Jb,Jc,JI],[JK,Jd,Ja,Jb,Jc,JI,Jh],[JK,Jd,KQ,Jb,Jc,Jf,Jh],[K9,Jl,Jn,Ja,Jb,Jc,Je],[K9,Jl,Jd,Ja,Jb,Jc,Jh],[Jp,JQ,Jj,Jd,Ja,Jb,Je,Jh],[Jp,Jx,Jn,Ja,Jb,Je],[Jp,Jx,Jd,Ja,Jb,Je,Jh],[Jp,Jo,Jj,Jd,Ja,Jb,Jc,Je],[Jp,Jo,Jd,Ja,Jb,Jc,Je],[Jp,Jo,Jd,Ja,Jb,Jc,Je,Jh],[Jp,Jn,Jj,Ja,Jb,Ji,Je],[Jp,Jn,Ja,Jb,Jr,Jc,Je],[Jp,Jn,Ja,Jb,Jc,Je,Jg],[Jp,Jn,Ja,Jb,Ji,Je],[Jp,Jn,Jy,Jb,Jc,Je],[Jp,KJ,Jd,Ja,Jb,Jc,Je],[Jp,JX,Jd,Ja,Jb,Jc,Je],[Jp,JX,Jd,Ja,Jb,Jc,Je,Jh],[Jp,Jj,Jd,Ja,Jb,Jc,Je,Jw],[Jp,Jj,Jd,Ja,Jb,Jc,Jh,Jg],[Jp,Jj,Jd,Ja,Jb,Ji,Je,Jh],[Jp,Jj,Jd,Ja,Ji,Je,Jg],[Jp,Ky,Ja,Jy,Jb,Jc,Je],[Jp,Ky,Ja,Jb,Jr,Jc,Je],[Jp,Jd,Ja,Jy,Jb,Jc,Je,Jg],[Jp,Jd,Ja,Jy,Jb,Ji,Je],[Jp,Jd,Ja,Jb,Jr,Jc,Je,Jh],[Jp,Jd,Ja,Jb,Jq,Jc,Je,Km],[Jp,Jd,Ja,Jb,Qd,Jc,Je],[Jp,Jd,Ja,Jb,Jc,Je,Vg],[Jp,Jd,Ja,Jb,Jc,Je,K7],[Jp,Jd,Ja,Jb,Jc,Je,Jw],[Jp,Jd,Ja,Jb,Jc,Jh,Jg],[Jp,Jd,Ja,Jb,Ji,Je,Km],[Jp,Jd,Ja,Jb,Ji,Je,Jh],[Jp,Jd,Ja,Jr,Jc,Je,Jg],[Jp,Jd,Ja,Ji,Je,Jg],[Jp,Jd,Jy,Jb,Jc,Je,Jh],[0x0000aa000a0aaa0a,Jd,Ja,Jb,Jc,Je],[Ko,Jd,Ja,Jb,Jc,JI,Je],[Ko,Jd,Ja,Jb,Jc,JI,Je,Jh],[Ko,Jd,Ja,Jb,Jc,Je],[Ko,Jd,Ja,Jb,Jc,Je,Jh],[XB,J8,Ja,Jb,Jc,Je,Jg],[KC,Vr,Ja,Jb,Jc,Je],[KC,JA,Ja,JY,Jb,Jc,Je],[KC,JA,Ja,Jb,Jc,Je,Jh],[KC,Jd,Ja,JY,Jb,Jc,Je],[KC,Ja,JY,Jb,Jc,Je],[QJ,Jo,Jd,Ja,Jb,Jc,Je],[QJ,Jv,Jd,Ja,Jb,Jc,Jg],[QJ,Jd,Ja,Jb,Jc,Jh,Jg],[KO,Jn,Ja,Jb,Jc,Je,Jg],[KO,JB,Jd,Ja,Jb,Jc,Jh],[KO,Jd,Ja,Kb,Jb,Jc,Je],[KO,Jd,Ja,Jb,Jc,Je,Jw],[KO,Jd,Ja,Jb,Jc,Jh,Jg],[KO,Jd,Ja,Jc,Ji,Je,Jg],[0x0000aaaa0000a2a2,KY,Ja,Jb,Jc,Je,Jg],[KI,Vs,Ja,Jb,Jc,Je],[KI,JJ,Ja,Kt,Jb,Jc,Je],[KI,JJ,Ja,Jb,K2,Jc,Je],[KI,Jd,Ja,Kt,Jb,Jc,Je],[KI,Jd,Ja,Jb,K2,Jc,Je],[KI,Ja,Kt,Jb,Jc,Je],[0x0000aaaa0000aaa0,Qu,Ja,Jb,Jc,Je,Jg],[Jl,QN,Jo,Jd,Ja,Jb,Jc,Je],[Jl,Qp,Jd,Ja,Jb,Jc,Je],[Jl,Qp,Jd,Ja,Jb,Jc,J7],[Jl,Jo,Jn,Ja,Jb,Jc,Je],[Jl,Jo,Jd,Ja,Q6,Jb,Jc,Je],[Jl,Jo,Jd,Ja,Jb,JL,Jc,Je],[Jl,Jo,Jd,Ja,Jc,Jh,Jg],[Jl,Vr,Ja,Jb,Jc,Je],[Jl,Vs,Ja,Jb,Jc,Je],[Jl,Jn,Ja,Jb,KF,Jc,Je],[Jl,Jn,Ja,Jb,J2,Jc,Je],[Jl,Jn,Ja,Jb,KM,Jc,Je],[Jl,Jn,Ja,Jb,Jc,Jh,Jg],[Jl,Jn,Ja,KM,Jc,Je],[Jl,Jn,Ja,Jc,Ji,Je,Jg],[Jl,QO,Ja,Jb,Jc,Je,Jg],[Jl,QP,Jd,Ja,Jb,J2,Jc,Je],[Jl,V7,Ja,Jb,Jc,Je],[Jl,J8,Ja,Jb,Jc,Je,Jg],[Jl,JA,Ja,JY,Jb,Jc,Je],[Jl,JA,Ja,Jb,Jc,Je,Jh],[Jl,Yt,Ja,Jb,Jc,Je],[Jl,Yu,Ja,Jb,Jc,Je],[Jl,Yv,Ja,Jb,Jc,Je],[Jl,KY,Ja,Jb,Jc,Je,Jg],[Jl,JJ,Ja,Kt,Jb,Jc,Je],[Jl,JJ,Ja,Jb,K2,Jc,Je],[Jl,Qu,Ja,Jb,Jc,Je,Jg],[Jl,Jd,Ja,Jb,J2,Jc,Jh],[Jl,Jd,Ja,Jb,JL,Jc,Jh,Jg],[Jl,Jd,Ja,Jb,JL,Ji,Je,Jh],[Jl,Jd,Ja,Jb,Jc,JF,Je],[Jl,Jd,Ja,Jb,Jc,JF,Je,Jh],[Jl,Jd,Ja,Jb,Jc,Kv,Je,Jh],[Jl,Jd,Ja,Jb,Jc,Je,Vh],[Jl,Jd,Ja,Jb,Jc,Je,VL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 170) (nx := stop_x_6) (decHints stop_P 1106 [0xb5705343015a02df,0x51351311d1a6f730,0xf56e0df6020fd1df,0x3c31df3ad0b04b9b,0x131af1df310f1df7,0xbcb0b501512f1df0,0xf65cb07b601fb600,0x54b030b40f51c362,0x458b40f53fb5168f,0xb55b01202df53050,0x15270b47540b40fe,0xc5c75c570b750b50,0x52430505010eb107,0xb354754525230570,0x353515352730b478,0x3b7f3b7f40f30545,0x2305ab313b7f3b7f,0x570b753530eb3153,0x50105b07c5c75c52,0x92eb31c505fb5350,0x54bdb2ab30521b52,0x7c80df10575c57b1,0xeb518f71f07c1010,0x7b07bdb050eb5050,0x10a3f4340a3f5435,0xb357b07b105107b0,0xdffb44f04bfb342f,0x362f342135054c81,0x5b3b44f95c7b1035,0x28b021255b53f1df,0x4cb4140b12c572c1,0x057b30549541b415,0x1917b5b9191907b1,0xf0df8b24208b00b2,0x04315af6af713b01,0xdf03f1043b0ccf21,0x4aaf3712190f3151,0x4171101df10291f3,0x4fb104fb07013f70,0x31f10f5f1c0bb0bb,0x3f411f431f101712,0xb027fb2701f21701,0x016f28b48b023b43,0xf2140ab0df3b24bf,0xf04b23f33f13bf0b,0x43f3d1df11c0b154,0x4f404a0df33b03b4,0x3182f031c0b172f5,0xc2f54f34a0dfc2f0,0xf1df08b670df89f1,0x2f242333f208cf15,0x3f3b4c9f13f13b48,0xdf31c82f3b43b074,0xf03f323f49cf07f1,0x0ab0df2103b2fb44,0x027421fe0df2403b,0x1c3203b4156f28b2,0x13fb3b23b1366f03,0x6febf16121ef1df2,0x1291fd1f11c10132,0x0104a0df3b031c0b,0x59f87f31c303b03b,0x03f0df01d1f30131,0xb31023f7364f0103,0x2f3d0f31f3c2f30f,0x13208b41c2fd1f3c,0x3030233f43f074f2,0xbcb48b08bcb8b030,0x84f8b00b8b0545f8,0xf08bd9fa4f0708b0,0x394fc3f048b0fc0d,0x03b01745c02035f2,0x06c0df3b070ca0df,0x1df4e1df01bb3b01,0x143b101010d3f13e,0xd3f10802df107010,0x097123171f3b055f,0xb1217b312302fb32,0x370765f7b0912108,0xf37023030420307b,0xb391612124219065,0x0130130313129137,0x01089f03017430ac,0x7b163b0101f1df7b,0x2133b0101407b1cb,0x902df107b8c3b1cb,0xb0df301286f28f10,0xb97174b4f10b17bb,0x12127970b9717970,0xc1991f21b4f01210,0x02120402021215c2,0xf021041217b617b1,0xb12103010180f131,0x12108b0701212104,0x2f015b3b010bb3b0,0x302101210101020e,0xb0163b014b012174,0x9017bbb0df307b1c,0xc4f4b02141045b41,0xb9175f204b1075f1,0xff21df1a1f1a1f10,0x38ff21dfa1f121ac,0x19b4f1c4f214b021,0x00001974b0191729]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jl,Jd,Ja,Jb,Jc,J7,Jg],[Jl,Jd,Ja,Jb,Jc,J7,Vh],[Jl,Jd,Ja,Jb,Jc,K6,Jg],[Jl,Jd,Ja,Kc,Jc,Je,Jg],[Jl,Jd,Ja,Kd,Jc,Je,Jg],[Jl,Jd,Ja,Jc,Ji,Je,Jg,Jw],[Jl,Jd,Ja,Jc,Ji,Jh,Jg],[Jl,Ja,JY,Jb,Jc,Je],[Jl,Ja,Kt,Jb,Jc,Je],[0x0000cc000c0ccc0c,Jd,Ja,Jb,Jc,J4,Je],[XC,JA,Ja,JY,Jb,Jc,Je],[XC,JA,Ja,Jb,Jc,Je],[XD,JJ,Ja,Kt,Jb,Jc,Je],[XD,JJ,Ja,Jb,Jc,Je],[KW,KJ,Jd,Ja,Jb,Jc,Je],[KW,Jd,Ja,Jb,Qd,Jc,Je],[KW,Jd,Ja,Jb,Jc,Je,K7],[KW,Jd,Ja,Jr,Jc,Je,Jg],[VO,JJ,Ja,Jb,K2,Jc,Je],[VO,JJ,Ja,Jb,Jc,Je],[VO,Jd,Ja,Jb,K2,Jc,Je],[KD,Jx,Jd,Ja,Jb,Je,Jh],[KD,Jo,Jd,Ja,Jb,Jc,Je],[KD,Jd,Ja,Jb,JL,Je,Vi],[KD,Jd,Ja,Jb,Jc,Je,Jw],[KD,Jd,Ja,Jb,Jc,Jh,Jg],[KD,Jd,Ja,Jb,Ji,Je,Jh],[Qk,Jd,Ja,Jb,Jc,Je,Jw],[Qk,Jd,Ja,Jb,Jc,Jh,Jg],[Qk,Jd,Ja,Ji,Je,Jg],[0x0000ff000000fc00,Jd,Ja,Jb,Jc,Je,Jw],[Jk,Jx,Qb,Ja,Jb,Je],[Jk,Jx,Jd,Ja,Jb,JI,Je,Jh],[Jk,Jx,Jd,Ja,Jb,Je,Kn],[Jk,Jx,Jd,Ja,Jb,Kn],[Jk,Jx,Jd,Ja,K0,Je,Jh],[Jk,Jo,Jj,Jd,Ja,Jb,Jc,Je],[Jk,Jo,Jv,Jd,Ja,Jb,Jc,Je],[Jk,Jo,Jd,Ja,Jb,Jc,JI,Je],[Jk,Jo,Jd,Ja,Jq,Jc,Je],[Jk,Jo,Jd,Ja,Jc,Je,Jw],[Jk,Jo,Jd,Ja,Jc,Jh,Jg],[Jk,Jn,Jd,Ja,Ji,Je,Jg],[Jk,Qb,Ja,Jb,Jc,Je,Jg],[Jk,Qb,Ja,Jb,Ji,Je],[Jk,QP,Jd,Ja,Jb,Jc,Je],[Jk,KJ,Jd,Ja,Jb,Jc,Je],[Jk,JX,Jd,Ja,Jb,Jc,Je],[Jk,JX,Jd,Ja,Jb,Jc,Je,Jh],[Jk,JS,Jd,Ja,Ji,Je,Jg],[Jk,Jj,Jd,Ja,Jb,Jc,Je,Jw],[Jk,Jj,Jd,Ja,Jb,Jc,Jh,Jg],[Jk,Qs,Jd,Ja,Jb,Jc,Je,Ke],[Jk,Jv,Jd,Ja,Jb,Jc,Jh,Jg],[Jk,Jv,Jd,Ja,Jb,Jc,Jg],[Jk,Jv,Jd,Ja,Jb,Ji,Je],[Jk,Jv,Jd,Ja,Jb,Ji,Je,Jh],[Jk,JB,Jd,Ja,Jb,Jc,Jh],[Jk,KY,Ja,Jb,Jc,Je,Jg],[Jk,Jd,Ja,VA,Jb,Jc,Je,Jg],[Jk,Jd,Ja,Jy,Jb,Jc,Je,Jg],[Jk,Jd,Ja,Kb,Jb,Jc,Je],[Jk,Jd,Ja,Jb,KF,Jc,Je],[Jk,Jd,Ja,Jb,J2,Jc,Jh],[Jk,Jd,Ja,Jb,Y3,Jc,Je],[Jk,Jd,Ja,Jb,Qd,Jc,Je],[Jk,Jd,Ja,Jb,Jc,JI,Je,Jw],[Jk,Jd,Ja,Jb,Jc,JI,Jh,Jg],[Jk,Jd,Ja,Jb,Jc,QE,Je,Jw],[Jk,Jd,Ja,Jb,Jc,Zr,Je],[Jk,Jd,Ja,Jb,Jc,Je,Vg],[Jk,Jd,Ja,Jb,Jc,Je,Zx],[Jk,Jd,Ja,Jb,Jc,Je,K7],[Jk,Jd,Ja,Jb,Jc,Je,VL],[Jk,Jd,Ja,Jb,Jc,Je,Zz],[Jk,Jd,Ja,Jb,Jc,KG,Jg],[Jk,Jd,Ja,Jb,Jc,K6,Jg],[Jk,Jd,Ja,Jb,Jc,Kn,Jg],[Jk,Jd,Ja,Jb,Jc,Kn,Zz],[Jk,Jd,Ja,Jb,Ji,Je,KG],[Jk,Jd,Ja,Jb,Ji,Kn],[Jk,Jd,Ja,K0,Jc,Jh,Jg],[Jk,Jd,Ja,QC,Ji,Je],[Jk,Jd,Ja,Kc,Jc,Je,Jg],[Jk,Jd,Ja,Jr,Jc,Je,Jg],[Jk,Jd,Ja,VG,Ji,Je],[Jk,Jd,Ja,Kd,Jc,Je,Jg],[Jk,Jd,Ja,Y4,Ji,Je],[Jk,Jd,Ja,Ji,Je,Jg,Jw],[Jk,Jd,Ja,Ji,Qg,Jg],[Jk,Jd,Ja,Ji,Jh,Jg],[Jk,Jd,Jy,Jb,Jc,Je,Jh],[0x0000ff000a0aff0a,Jd,Ja,Jb,Jc,Je],[0x0000ff000c0cff0c,Jd,Ja,Jb,Jc,Je,Jg],[XG,Jd,Ja,Jb,Jc,Je],[XG,Jd,Ja,Jb,Jc,Je,Jh],[0x0000ff0f0000ff0c,Jo,Jd,Ja,Jb,Jc,Je],[Kp,Jo,Jd,Ja,Jb,Jc,Je],[Kp,Jd,Ja,Jb,Jc,Jh,Jg],[Vl,Jd,Ja,Jb,Jc,JF,Je],[0x0000ffff0000aaa0,JA,Ja,Jb,Jc,Je],[JG,JQ,Jj,Jd,Ja,Jb,Je],[JG,Jo,Jj,Jd,Ja,Jb,Jc,Je],[JG,JX,Jd,Ja,Jb,Jc,Je],[JG,Jj,Jd,Ja,Jb,Jc,Jh,Jg],[JG,Jj,Jd,Ja,Jb,Ji,Je,Jh],[JG,JA,Ja,Jb,Jc,Je],[JG,JA,Ja,Jb,Jc,Je,Jh],[JG,Jv,Jd,Ja,Jb,Jc,Jg],[JG,JB,Jd,Ja,Jb,Jc,Jh],[JG,Vz,Ja,Jb,Jc,Je],[JG,Jd,Ja,Jb,KF,Jc,Je],[JG,Jd,Ja,Jb,J2,Jc,Jh],[JG,Jd,Ja,Jb,Jc,JF,Je],[JG,Jd,Ja,Jc,Ji,Jh,Jg],[JE,JU,Jd,Ja,Jb,Jc,Jh],[JE,JU,Jd,Ja,Jc,Ji,Je],[JE,JU,Jd,Jb,Jc,Jh],[JE,Jj,Jd,Ja,Jb,Jc,Je,Jw],[JE,Jj,Jd,Ja,Jb,Jc,Jh,Jg],[JE,Jj,Jd,Ja,Ji,Je,Jg],[JE,J8,Ja,Jb,Jc,Je,Jg],[JE,Jv,Jd,Ja,Jb,Jc,Jh],[JE,Jv,Jd,Ja,Jb,Jc,Jg],[JE,JB,Jd,Ja,Jb,Jc,Jh],[JE,Qu,Ja,Jb,Jc,Je],[JE,Jd,Ja,Kb,Jb,Jc,Je],[JE,Jd,Ja,Kc,Jc,Je,Jg],[JE,Jd,Ja,Jr,Jc,Je,Jg],[JE,Jd,Ja,Kd,Jc,Je,Jg],[JE,Jd,Ja,Jc,Ji,Je,Jw],[JE,Jd,Ja,Jc,Ji,Jh,Jg],[QK,Jd,Ja,Jc,Ji,Je,Jg],[XH,Jo,Jd,Ja,Jb,Jc,Je],[VP,Jo,Jj,Jd,Ja,Jb,Jf,Je],[VP,Jd,Ja,Q6,Jb,Jf,Je],[JN,Jd,Ja,Jb,Kv,Jf,Je],[JN,Jd,Ja,Kd,Jf,Je,Jg],[VQ,Jd,Ja,Jb,Ji,Jf,Je],[0x00aaaaaa00aa88aa,Jd,Ja,Jb,Jc,Je],[XL,Jd,Ja,Jb,Jc,Je],[XL,Jd,Ja,Jb,Jc,Je,Jg],[0x00aaffff00aaccee,Jd,Ja,Jb,Jc,Je],[0x00aaffff00aaf0fa,Jd,Ja,Jb,Jc,Je],[JC,Jj,JB,Ja,Jb,Jf,Je],[JC,Jj,Jd,Ja,Jr,Jf,Je,Jg],[Vn,Jj,Jd,Ja,Jb,Jf,Je,Ke],[Vn,Qs,Jd,Ja,Jb,Jc,Jf,Je],[JQ,Jo,Jj,Jd,Ja,Jb,Jf,Je],[JQ,Jj,Jv,Ja,Jb,Jf,Je],[JQ,Jj,Jd,Ja,Jb,Jf,Kf],[JQ,Jj,Jd,Ja,Jb,Jf,Jh,Jg],[JQ,Qr,Jd,Ja,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 170) (nx := stop_x_6) (decHints stop_P 1072 [0xc2f0b178b19a02df,0x03017b010b174919,0x1015c07b07b1014b,0xfd1f10b102101c13,0x75f31015b179f179,0x3b21212acf38f131,0xf10b1313120289f2,0x7b4b10101070ca0d,0x7050abfbab101010,0xc85f51307c50eb14,0x107b16fb05350507,0x317041d11df010cb,0xe9f5408f1df12375,0xf53121f1357cb213,0xf9f50b13130b17f9,0x513d4f57af1df513,0x1f3148f53539f1df,0xd4f48f3f1f3f1f3f,0x0b7cb4570b213f1f,0x07cb7cbd11df40b1,0x1043b0ccf21040b1,0x353db07f3441df15,0xdeb58f7515db96f5,0x58f99af91f0b2121,0x1c31f3596f30bc8f,0x99f75740f0399f73,0x7cb0fc0df1799f70,0x212120b710b7010b,0xb093b43b0212701f,0x0178f31031c08b48,0xe0df3b200b016f21,0x15b6f1cb0bf2140d,0x677fabf75436d04b,0x30cb96f62f0af030,0xfb0b0195f0362f35,0x0b95f3022f722f35,0xe1df070af531bbf3,0x70f1df503507347c,0xb36f352f1df0a6f5,0xf0df253b6f239f08,0x468f57230300b208,0x0b24520b2054540b,0x10b10b10b2150521,0x20120b130b58f10b,0x0df520b20535400b,0x570b505251301cbb,0x8f530cb050b7cb13,0x121f5756d7506017,0x50b7cb1cb5750b75,0x0b178f5700b01e2f,0x6502f30b530b10b7,0x4843c0df43c0df45,0x0f13580f10505a3f,0x062f31054b0501c8,0x180f7500b3cb30b3,0x0b5d4f31c30b7170,0xb30bac1536f53535,0xf119fd1f30b30b30,0xf0b10bf9f16df11d,0x502df48f3fbf302d,0x40f595f0af6d3731,0xdf02411d6d3536d3,0x7cb13cb02b6f0c80,0x3db21b0cb2cb050b,0xeb15216121237531,0x098f51350188f0b5,0x1045dbeb10101021,0xfab15108b141df15,0x1e4f0301512021c6,0xe4f70a41df3c6f04,0x10eb1500b07011af,0x7c97c10262f39396,0xab07027c2023ab70,0x5011af0b1eb15ab4,0x35f9f1eb1a5feb12,0x1393aba5f5101e4f,0x8f51313131321257,0x154919a8f363931a,0xb5f4b0a31dfd6f20,0x0c5f360353517b91,0x3b31dff1f030714b,0x47577c3f1fb5fc5f,0xb70ab7607dc2097c,0x9607b62f7b357c9f,0x0307b3907e6f7b7c,0x1357b0e6f3704201,0x062f353580f054b0,0x5f5d4f1eb10104b7,0xf5eb105135d01dfb,0xf5105701c5f79f48,0x238513053562afa8,0xdbae0dfdbb8f7021,0x4155c04b41eb549f,0x430103043ab4b015,0x35c702077bf5c210,0x5fae0df502f0df07,0xbb8f01d5f40b404d,0xac1df08b2241df5d,0xb4af018b0502522f,0xb526d3af3b43b413,0xab2918babbcf4af8,235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[JQ,Qc,Jd,Ja,Jb,Jf,Jh],[JQ,Jv,Jd,Ja,Jb,Jc,Jf,Jg],[JQ,JB,Jd,Ja,Jb,Jc,Jf,Jh],[JQ,Jd,Ja,Q6,Jb,Jf,Je],[JQ,Jd,Ja,Jb,Xk,Jf,Je],[JQ,Jd,Ja,Jb,J2,Jf,Jh],[JQ,Jd,Ja,Jb,VH,Je],[Qn,Jd,Ja,Jb,Q9,Je],[0x00ff00ff0ff00ff0,Jd,Ja,Jb,Jf,Je],[Vo,Jd,Ja,Jb,JL,Jf,Je],[Vo,Jd,Ja,Jb,Jf,Je],[0x03fc03fc03fc03fc,Jd,Ja,Jb,Jf,Je],[XR,KJ,Jd,Jb,Jc,Jf,Je],[0x050f050f040c040c,Jd,Ja,Jb,Jc,Jf,Je],[XV,Jd,Ja,Jb,Jc,Jf,Jh],[JH,Jd,Ja,Jb,Jc,JI,Je],[0x0aff0aff08cc08cc,Jd,Ja,Jb,Jc,Jf,Je],[JO,KJ,Jd,Jr,Jc,Jf,Je],[XX,Jd,Ja,Jc,Jf,Je,Jg],[0x0e0e0e0e0c0e0c0e,Jd,Ja,Jb,Jc,Jf,Je],[XZ,JJ,Ja,Jb,Jc,Jf,Je],[XZ,Jd,Ja,Jb,Jc,Jf,Je],[QN,Jo,Jj,Jd,Ja,Jb,Jf,Je],[QN,Jd,Ja,Jb,Y9,Jf,Je],[Jx,JX,Jd,Ja,Jb,Jf,Je],[Jx,JX,Jd,Ja,Jb,Jf,Je,Jh],[Jx,JD,Jd,Ja,Jb,Je,Jh],[Jx,JD,Jd,Ja,K0,Je],[Jx,Jd,Ja,Jb,KT,Je,Jh],[Jx,Jd,Ja,Jb,JI,Je],[Jx,Jd,Ja,Jb,JI,Je,Jh],[Jx,Jd,Ja,Jb,QF,Je,Jh],[X2,Jd,Ja,Jb,Jc,Jf,Jh],[VV,Jj,Jd,Ja,Jb,Jc,Jf,Je],[VV,Jj,Jd,Ja,Jb,Jc,Jf,Kf],[Jo,Jn,Jj,Ja,Jb,Jc,Jf,Je],[Jo,JX,Jd,Ja,Jb,Jc,Jf,Je],[Jo,QY,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jj,Jv,Ja,Jb,Jc,Jf,Je],[Jo,Jj,Jd,Ja,Jb,JL,Jf,Je],[Jo,Jj,Jd,Ja,Jr,Jc,Jf,Je],[Jo,Jj,Jd,Ja,Jc,Jf,Jh,Jg],[Jo,V8,Jd,Ja,Jb,Jc,Jf,Je],[Jo,0xaa0aaa0aaa08aa08,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Yp,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Yp,Ja,Jb,Jc,Jf,Je],[Jo,Qr,Jd,Ja,Jb,Jc,Je],[Jo,JD,Jd,Ja,Jb,Jc,Je],[Jo,JD,Jd,Ja,Jb,Jc,Je,Jh],[Jo,Qc,Jd,Ja,Jb,Jc,Jf,Jh],[Jo,Jv,Jd,Ja,Jc,Jf,Jg],[Jo,Vz,Ja,Jb,Jc,Jf,Je],[Jo,Jd,Ja,Jb,VH,Jc,Je],[Jo,Jd,Ja,Jb,Jc,Vc,Je],[Jo,Jd,Ja,Jb,Jc,Zj,Je],[Jo,Jd,Ja,Jb,Jc,0xffff000fffff000c,Je],[Jo,Jd,Ja,Jb,Jc,KT,Je],[Jo,Jd,Ja,Jb,Jc,JI,Je],[Jo,Jd,Ja,Jb,Jc,QF,Je],[Jo,Jd,Ja,QB,Jc,Jf,Je],[Jo,Jd,Ja,Jr,Jc,Jf,Je],[Jo,Jd,Ja,Jc,Kv,Jf,Je],[0x0f0f0f0f0c0e0c0e,Jd,Ja,Jb,Jc,Jf,Je],[0x0f0f0f0f0e0c0e0c,Jd,Ja,Jb,Jc,Jf,Je],[X4,Jd,Ja,Jb,JL,Jf,Je],[VW,Qb,Ja,Jb,Jc,Je],[Jn,Kg,Jj,Jb,Ji,Jf,Je],[Jn,JX,Ja,Jb,Jc,Jf,Je],[Jn,V1,Ja,Jb,Jc,Jf,Je],[Jn,Jj,Ja,Jb,Jc,Jf,Jh,Jg],[Jn,Jj,Ja,Jb,Ji,Jf,Je,Jh],[Jn,Jj,Ja,Ji,Jf,Je,Jg],[Jn,Jj,Jy,Jb,Ji,Jf,Je],[Jn,Jv,Ja,Jb,Jc,Jf,Jg],[Jn,JB,Ja,Jb,Jc,Jf,Jh],[Jn,Jd,Ja,Jb,Jc,JF,Jf,Je],[Jn,Jd,Ja,Jb,Jc,JI,Je],[Jn,Jd,Ja,Jb,Jc,J4,Je],[Jn,Jd,Ja,Jc,Ji,Jf,Jh,Jg],[Qb,JD,Ja,Jb,Jc,Je],[KJ,Kg,Jd,Jb,Jc,Jf,Je],[KJ,Jd,Ja,Jr,Jc,Jf,Je,Jg],[0x3232323232303230,JJ,Ja,Jb,Jc,Jf,Je],[JT,Jd,Ja,Jb,Jc,JI,Je],[JT,Jd,Ja,Jb,Jc,J4,Je],[JT,Jd,Ja,Jb,Jc,J4,Je,Jg],[0x3330333030303030,Jd,Ja,Jb,Jc,Kv,Jf,Je],[JU,0xaa22aa22aa20aa20,Ja,Jb,Jc,Jf,Je],[JU,Qu,Ja,Jb,Jc,Jf,Je],[JU,Jd,Ja,Jb,Q9,Jc,Je],[JU,Jd,Ja,Jc,Ji,Jf,Jh,Jg],[JU,Jd,Jc,Ji,Jf,Jh,Jg],[Ya,Jd,Ja,Jb,Jr,Jc,Jf,Je],[0x333333333c3c3c3c,Jd,Jb,Jc,Jf,Je],[Ye,JB,Jd,Jb,Jc,Jf,Jh],[VZ,JA,Jb,Jc,Jf,Je,Jh],[Kg,Jj,Jd,Ja,Ji,Jf,Je,Jg],[Kg,Jj,Jd,Jb,Jc,Jf,Jh,Jg],[Kg,Jj,Jd,Jb,Ji,Jf,Je,Jh],[Kg,Jd,Ja,Jr,Jc,Jf,Je,Jg],[Kg,Jd,Jb,Jr,Jc,Jf,Je,Jh],[0x5500ff005500dd00,Jd,Ja,Jb,Jc,Je,Jh],[Yh,Jd,Ja,Jb,Jc,Je],[Yh,Jd,Ja,Jb,Jc,Je,Jh],[Yi,Jd,Ja,Jb,Jc,Je],[QT,JA,Ja,Jb,Jc,Jf,Je],[QT,JA,Ja,Jb,Jc,Jf,Je,Jh],[QT,Jd,Ja,Jb,Jc,Jf,Je],[QT,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Yj,Jd,Ja,Jb,Jc,Jf,Je],[Yj,Jd,Ja,Jb,Jc,Jf,Je,Ke],[JX,Jd,Ja,Jb,Jc,Jf,Kf],[JX,Jd,Ja,Jb,Jc,Jf,Kf,Jh],[JX,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[JX,Jd,Ja,Jb,Jc,Zp,Je],[JX,Jd,Ja,Jb,Jc,Zp,Je,Jh],[JX,Jd,Ja,Jb,Ji,Jf,Je],[JX,Jd,Ja,Jb,Ji,Jf,Je,Jh],[QU,Jd,Ja,Jb,Jc,Jf,Je],[QU,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JS,Jd,Ja,Jb,Jc,J4,Je],[V5,Jd,Ja,Jb,Jc,Jf,Jh],[0xa0a0a0a0aaa2aaa2,Jd,Ja,Jb,Jc,Jf,J7],[QY,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[QY,Jd,Ja,Jb,Ji,Jf,Je,Jh],[Jj,JD,Ja,Jb,Jq,Jc,Je],[Jj,JD,Ja,Jb,Jc,Je,Jh],[Jj,JD,Ja,Jb,Jc,Je,Jg],[Jj,KL,Ja,Jb,Jc,Jf,Kf],[Jj,Qs,Ja,Jb,Jc,Jf,Je,Ke],[Jj,Qt,Ja,Jb,Ji,Jf,Je],[Jj,Jv,Ja,Jb,Jc,Jf,Jh,Jg],[Jj,Jv,Ja,Jb,Jc,Jf,Jg],[Jj,Jv,Ja,Jb,Ji,Jf,Je],[Jj,Jv,Ja,Jb,Ji,Jf,Je,Jh],[Jj,JB,Ja,Jb,Jc,Jf,Je,Jw],[Jj,JB,Ja,Jb,Jc,Jf,Jh],[Jj,JB,Ja,Jb,Jc,Jf,Jh,Jg],[Jj,JB,Ja,Ji,Jf,Je,Jg],[Jj,Jd,Ja,Jy,Ji,Jf,Je,Jg],[Jj,Jd,Ja,Jb,YV,Jf,Je,Jh],[Jj,Jd,Ja,Jb,QB,Jf,Je,Jh],[Jj,Jd,Ja,Jb,JL,Jf,Jh,Jg],[Jj,Jd,Ja,Jb,Jc,Jf,Je,0xffffffff54fc54fc],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Qh],[Jj,Jd,Ja,Jb,Jc,Jf,Kf,Jg],[Jj,Jd,Ja,Jb,Jc,Jf,Kf,Qh],[Jj,Jd,Ja,Jb,Jc,JI,Je],[Jj,Jd,Ja,Jb,Jc,JI,Je,Jh],[Jj,Jd,Ja,Jb,Jc,J4,Je],[Jj,Jd,Ja,Jb,Jc,JW,Je],[Jj,Jd,Ja,Jb,Jc,JW,Je,Jh],[Jj,Jd,Ja,Jb,Jc,VK,Je],[Jj,Jd,Ja,Jb,JF,Jf,Je],[Jj,Jd,Ja,Jb,JF,Jf,Je,Jh],[Jj,Jd,Ja,Jb,Kv,Jf,Je,Jh],[Jj,Jd,Ja,Jb,Ji,Jf,Je,Kf],[Jj,Jd,Ja,Jb,Ji,Jf,Kf],[Jj,Jd,Ja,QA,Jr,Jf,Je],[Jj,Jd,Ja,Xo,Ji,Jf,Je],[Jj,Jd,Ja,Jr,Jc,Jf,Jh,Jg],[Jj,Jd,Ja,Kd,Jf,Je,Jg],[Jj,Jd,Ja,Ji,Jf,Je,Jg,Jw],[Jj,Jd,Ja,Ji,Jf,Jh,Jg],[Jj,Jd,Jy,Jb,Jc,Jf,Jh,Jg],[Jj,Jd,Jy,Jb,Ji,Jf,Je,Jh],[Jj,Ja,Kb,Jb,Jc,Jf,Je],[Jj,Ja,Kb,Jb,Jc,Jf,Je,Jg],[V8,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[0xaa00aa00aaa2aaa2,Jd,Ja,Jb,Jc,Jf,Je,Ke],[V9,Jd,Ja,Jb,Jc,Jf,Je,Jg],[J8,Ja,Jb,Xl,Jc,Jf,Je],[Vy,Jd,Ja,Jb,Jc,JF,Jf,Je],[0xaaa0aaa0a2a0a2a0,Ja,Jb,Jc,Jf,Je],[JA,0xaaa0aaa0eeeceeec,Ja,Jb,Jc,Jf,Je],[JA,Jd,Ja,Jb,Jc,Jf,Xz],[JA,Ja,0xcccccccceeeceeec,Jb,Jc,Jf,Je],[JA,Ja,VB,JY,Jb,Jf,Je],[JA,Ja,JY,Jb,Jc,Jf,Je,Jh],[JA,Ja,Jb,JL,Jf,Je],[JA,Ja,Jb,JL,Jf,Je,Jh],[JA,Ja,Jb,Jc,Jf,Je,Xz],[JA,Ja,Jb,Jc,Jf,Je,0xffffffffeeeceeec],[JA,Ja,Jb,Jc,Jf,Xz],[JA,Ja,Jb,Jc,0xffff444cffff444c,Je],[JA,Ja,KM,Jc,Jf,Je],[JA,JY,Jb,Jc,Jf,Je,Jh],[Xa,Ja,Jb,K3,Jf,Je],[QZ,JB,Ja,Jb,Jc,Je],[QZ,Jd,Ja,Jb,Jc,Jh],[QZ,Jd,Ja,Jc,Ji,Je,Jg],[Qr,Jv,Ja,Jb,Jc,Je],[Qr,Jd,Ja,Jb,Jc,Ji,Je],[Yr,Jd,Ja,Jb,Jc,Je,Jh],[Q0,Jd,Ja,Jb,Jc,Je],[Q0,Jd,Ja,Jb,Jc,Je,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 170) (nx := stop_x_6) (decHints stop_P 1352 [0x9005f02540ba02df,0x8bab203705f4af0b,0xbdb011df52105bcf,0xc35c7b1310121910,0x1df25e9f25252501,0x1df13b506ffb719a,0x54053b513b450595,0xfb53b50353cb7eb0,0x17b3beb3b1424525,0xf5f41dff6fdb123b,0x0b04b1403b1eb049,0xb4cb17c340b34340,0x035cbd11dfcb4b0c,0xf3715054505d11df,0x191023b541abd11d,0x8af791043b0be0df,0x52db51eb15db0510,0x0df2c5022f0db11c,0xf341df510dbdcf6e,0xdb6f0df03feb10f6,0x0dcf2c91f25c26d5,0xdb3b0311df72db3b,0x3b054b11df11c210,0xf03b5aa0df1eb320,0xb5aa0df1ebdbaa0d,0x90f341023724102d,0xdb529af07f732ccf,0x9dcf7b60f205fdb7,0x32db321212db296f,0x0257db3eb7db32db,0x1611df1db51611df,0xf2db611df35f07f3,0x057db7c8fdb5611d,0x51db911df1ebb8f5,0x051052d51df50240,0x25621dfb4febf6f5,0x751eb1523b2424db,0x3be5f4ab7c141470,0xb2b353fab7310301,0x3041f4f53fe5f410,0x3f331f030305b99f,0x13f474fb07c99f05,0x05c3077c7b05c3b0,0x120f4f4507cab07b,0x70704548b347217f,0x0153f404b7070730,0xf215c42078b417f7,0x40b1015c162f3062,0x0b153510cb10cb02,0xc5c15c135c15c124,0x5355b1baf3193131,0xdf1a8feb253eb31c,0xb3985f25751df951,0x074077b3731c5c17,0x317c101017c107c3,0xb70df01f8f5bf1c0,0xdaf018b1eaf32daf,0xbcafdaf0b70df413,0xeafeaf07f0df350e,0x04743400b0fb5c02,0x03b050c1df4b3434,0xb0503b0cc0df3b7c,0x0507c3b051c1df0e,0x03b0cc0df3b7c03b,0x7c5541df040541df,0x8b3b413b41403b40,0xf8b391518bab8b41,0xb8b3bab43bab2c1d,0x70dfe5f3b13b48ba,0xf2c1dfe41df013bb,0x503b203b2c6fc41d,0x07d6f23c1df014b0,0xb7db07db40414073,0xbfbfaf4b11c58b00,0xf1cb7abfaf4b3b1a,0xcf16f10bf00b4016,0x6f10bf0b4b010b0c,0x4f0505410cb30b31,0xf8afecffcf47b140,0xfb41703d5f02c53a,0xdcffb37f065207c7,0x50dbffb2fb04af7c,0x2f0301bf7cfb7fb6,0xbf7cfb4fb222ffbe,0xf27f37f2b5b20b01,0x634f02bf4250fb22,0x702029f50fe1df20,0xf57b0bcf7c6e0df0,0x67f035b30647f38b,0x334f2bf47f30b04b,0xbfeb0df8f0df082f,0xdf040941df4b00b6,0xf3bac1df8e0df7e0,0xdfe8f04b521cb0b8,0x20ee0df2512aba70,0x8f30db0df2501915,0x5bf403b50191502f,0xdf40ecf3b5019151,0x0b408b2cbab419d1,0xb400b8b241b2cb4b,0x4b0b4b0303139f00,0x14048b217f1df4cb,0x3bf3d1df40f0df40,0x0f0df08b241b248b,0x030315f1df048b40,0x1df10373051df301,0x1f4f72fa1f3cafad,0xa70df10ba1f5c1df,0xdf88fa1f57f001df,0x1fd8f9ba1f27f001,0xf407b0df204b1afa,0xdf1041f6fa70dfe8,0x8f5bf70b70df2b70,0xf3bfcf413b413b3f,0x51df3b72d1df9d1d,0x8f101cb0df413b75,0x4b23febeaf602dff,0x707b0df70abfb5b0,0xff31df3c1df0375c,0xf6bf10b5f0b4b02b,0xffafd1f54f79f3da,0x7f5bad53f5b32c1d,0xfd8f6d36d47f1bf3,0x2df13c5fe4f79f57,0xbf04b33f21a0df60,0xf02b0eb0df4b43f6,0x1df212123ad1df6b,0x8b0267f3138bf084,0xab218b6d08b011c5,0x0df020cb240aa0df,0x10b079bf4fd1df9b,0x9ffba1f5c1df1a1f,0x501400b3b013b100,0x0df07501cc0df13b,0xb155f0404f0df04f,0x10500b013b010bb3,0x07ca5010a70df07c,0xc155b5751df3b101,0x013b501cc0df1507,0xc1dfd3f010fb5107,0xa0df18f07cc80df1,0x90302107cc80df01,0xfeb309ab61969ab0,0x010eb3eb0eb0eb80,0x3701ebab03080907,0xf00b4040cb2cb0ab,8598266795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[0xaaaa00aaa0a000a0,Jd,Ja,Jb,Jc,Je],[0xaaaa00aaaaaa0088,Jd,Ja,Jb,Jc,Je,Jh],[JD,Jd,Ja,Jb,Kc,Jc,Je],[JD,Jd,Ja,Jb,Jc,Je,Ke],[JD,Jd,Ja,Jb,Jc,Je,Jw],[JD,Jd,Ja,Jb,Jc,0xffffffff88880088],[JD,Jd,Ja,Jb,Jc,Kn],[JD,Jd,Ja,Jb,Jc,Jh,Jg],[JD,Jd,Ja,Jb,Ji,Je,Jh],[JD,Jd,Ja,VG,Ji,Je],[JD,Jd,Ja,Ji,Je,Jg],[0xaaaa00aaaaaa22aa,Jd,Ja,Jb,Jc,Je,Jh],[Ys,Jd,Ja,Jb,Jc,Jf,Jh],[KL,Jd,Ja,Jb,Jc,Jf,Jg],[KL,Jd,Ja,Jb,Jc,Jf,Vh],[Yw,Jd,Ja,Jb,Jc,Jf,Jg],[Jv,Jd,Ja,Jb,J2,Jc,Jf,Jh],[Jv,Jd,Ja,Jb,QB,Jc,Jf,Je],[Jv,Jd,Ja,Jb,Jc,JF,Jf,Je],[Jv,Jd,Ja,Jb,Jc,JI,Je],[Jv,Jd,Ja,Jc,Ji,Jf,Jh,Jg],[Jv,Jd,Ja,Jc,Ji,Jf,Jg],[Jv,Ja,Jb,KF,Jc,Jf,Je],[Jv,Ja,Jb,Jr,Jc,Jf,Je],[JB,Jd,Ja,Jb,Jc,Jf,J7],[JB,Jd,Ja,Jc,Ji,Jf,Je,Jw],[JB,Jd,Ja,Jc,Ji,Jf,Jh,Jg],[JB,Jd,Kb,Jb,Jc,Jf,Jh],[JB,Ja,Jy,Jb,Jc,Jf,Je],[JB,Ja,Jr,Jc,Jf,Je],[JB,Ja,Jr,Jc,Jf,Je,Jg],[0xaaaaaaaaa0a8a0a8,Jd,Ja,Jb,Jc,Jf,J7],[0xaaaaaaaaa200a200,Ja,Jb,Jc,Jf,Je],[0xaaaaaaaaa2a0a2a0,Ja,Jb,Jc,Jf,Je],[KY,Ja,Jc,Ji,Jf,Je,Jg],[JJ,Jd,Ja,Jb,Jc,Jf,Kf],[JJ,YA,Ja,Jb,Jc,Jf,Je],[JJ,Ja,0xcecececececccecc,Jb,Jc,Jf,Je],[JJ,Ja,KQ,Jb,Jc,Jf,Je],[JJ,Ja,VB,Kt,Jb,Jf,Je],[JJ,Ja,Jb,YW,Jc,Jf,Je],[JJ,Ja,Jb,QC,Jc,Jf,Je],[JJ,Ja,Jb,0xfefefefefefcfefc,Jc,Jf,Je],[JJ,Ja,Jb,Jc,Jf,Kf],[JJ,Ja,Jb,Jc,0xffff4444ffff44cc,Je],[Vz,Ja,Jb,JL,Jf,Je],[Jd,Yz,Ja,Jb,Jc,Jf,Je],[Jd,YA,Ja,Jb,Jc,Jf,Je],[Jd,0xaf0faf0fae0cae0c,Ja,Jb,Jc,Jf,Je],[Jd,0xbb33bb33ba30ba30,Ja,Jb,Jc,Jf,Je],[Jd,Xd,Ja,Jr,Jc,Jf,Je,Jg],[Jd,Xd,Jb,Qd,Jc,Jf,Je],[Jd,JP,Ja,Jb,Jc,J4,Je],[Jd,JP,Ja,Jb,Jc,J4,Je,Jg],[Jd,Q3,Jc,Ji,Jf,Jh,Jg],[Jd,Ja,Xg,Jb,Jr,Jc,Jf,Je],[Jd,Ja,0xececececeeeceeec,Jb,J2,Jc,Jf,Je],[Jd,Ja,Jy,Jr,Jc,Jf,Je,Jg],[Jd,Ja,Kb,Jc,Ji,Jf,Je,Jg],[Jd,Ja,Jb,KF,Jc,Vc,Je],[Jd,Ja,Jb,YS,Jc,Jf,Jh],[Jd,Ja,Jb,Xl,Jc,Jf,Je],[Jd,Ja,Jb,Xl,Jc,Jf,J7],[Jd,Ja,Jb,J2,JL,Jf,Jh],[Jd,Ja,Jb,J2,Jc,Jf,KG],[Jd,Ja,Jb,J2,Jc,Jf,0xffffffffccc0ccc0],[Jd,Ja,Jb,YW,Jc,Jf,Je],[Jd,Ja,Jb,0xf3f3f3f3f2f0f2f0,Jc,Jf,Je],[Jd,Ja,Jb,0xf5fff5ffc4ccc4cc,Jc,Jf,Je],[Jd,Ja,Jb,0xf5fff5fff4fcf4fc,Jc,Jf,Je],[Jd,Ja,Jb,Y1,Jc,Jf,Je],[Jd,Ja,Jb,Jr,Jc,Jf,0xffffffff040c040c],[Jd,Ja,Jb,Jr,Jc,Jf,Kf],[Jd,Ja,Jb,Y2,Jc,Jf,Je],[Jd,Ja,Jb,Y2,Jc,Jf,J7],[Jd,Ja,Jb,0xfafafafaf2f0f2f0,Jc,Jf,Je],[Jd,Ja,Jb,0xfafafafaf8f0f8f0,Jc,Jf,Je],[Jd,Ja,Jb,Jq,Jc,JI,Je],[Jd,Ja,Jb,Jq,Jc,QE,Je],[Jd,Ja,Jb,Q9,Jc,Jh],[Jd,Ja,Jb,0xff005500ff005f00,Jc,Je,Jg],[Jd,Ja,Jb,JL,Jc,JI,Je],[Jd,Ja,Jb,Jc,0xffcc0000ffcc0f0c,Je],[Jd,Ja,Jb,Jc,0xfff00000fff03330,Je],[Jd,Ja,Jb,Jc,Zh,Jf,Je],[Jd,Ja,Jb,Jc,0xfff5fff5fcf4fcf4,Jf,Je],[Jd,Ja,Jb,Jc,Zk,Je],[Jd,Ja,Jb,Jc,Zk,Je,Jh],[Jd,Ja,Jb,Jc,0xffff0033f0f00030,Je],[Jd,Ja,Jb,Jc,Zl,Je],[Jd,Ja,Jb,Jc,Zl,Je,Jh],[Jd,Ja,Jb,Jc,0xffff00aaf0f000a0,Je],[Jd,Ja,Jb,Jc,KT,Je,Jw],[Jd,Ja,Jb,Jc,KT,Jh,Jg],[Jd,Ja,Jb,Jc,Zm,Je,Jw],[Jd,Ja,Jb,Jc,0xffff00ff88880088,Je],[Jd,Ja,Jb,Jc,JI,Je,Jw],[Jd,Ja,Jb,Jc,JI,Kn],[Jd,Ja,Jb,Jc,JI,Kn,Jh],[Jd,Ja,Jb,Jc,JI,Jh,Jg],[Jd,Ja,Jb,Jc,JI,Jg],[Jd,Ja,Jb,Jc,J4,Zr,Je],[Jd,Ja,Jb,Jc,J4,Je,Jw],[Jd,Ja,Jb,Jc,J4,Jh,Jg],[Jd,Ja,Jb,Jc,QE,Je],[Jd,Ja,Jb,Jc,QE,Je,Jh],[Jd,Ja,Jb,Jc,QE,Je,Jg],[Jd,Ja,Jb,Jc,QE,Je,Jw],[Jd,Ja,Jb,Jc,QF,Je,Jw],[Jd,Ja,Jb,Jc,QF,Jh,Jg],[Jd,Ja,Jb,Jc,Xu,Je,Jw],[Jd,Ja,Jb,Jc,Xu,Jh,Jg],[Jd,Ja,Jb,Jc,0xffff00ffffff00fc,Je,Jw],[Jd,Ja,Jb,Jc,JW,Je],[Jd,Ja,Jb,Jc,JW,Je,Jh],[Jd,Ja,Jb,Jc,VK,Je],[Jd,Ja,Jb,Ji,JI,Je],[Jd,Ja,Jb,Ji,JI,Je,Jh],[Jd,Ja,KF,Jc,Ji,Jf,Je],[Jd,Ja,KM,Jc,Jf,Je,Jg],[Jd,Ja,KM,Jc,Jf,Je,0xfffffffff2f0f2f0],[Jd,Ja,Kc,Jc,Jf,Jh,Jg],[Jd,Ja,Xo,Jr,Jc,Jf,Je],[Jd,Ja,YZ,Jc,Jf,Je,Jg],[Jd,Ja,Jr,Jc,Jf,Je,Ke],[Jd,Ja,Jr,Jc,Jf,Jh,Jg],[Jd,Ja,Y5,Jc,Jf,Je,Jg],[Jd,Ja,JL,Ji,Jf,Jh,Jg],[Jd,Ja,KS,Ji,Jf,Je,Jw],[Jd,Ja,KS,Ji,Jf,Jh,Jg],[Jd,Ja,Y6,Ji,Jf,Je,Jg],[Jd,Ja,Va,Ji,Jf,Je,Jg],[Jd,Ja,Jc,JF,Jf,Jh,Jg],[Jd,Ja,Jc,JF,Jf,Jg],[Jd,Ja,Jc,Kv,Jf,Je,Ke],[Jd,Ja,Jc,Kv,Jf,Jh,Jg],[Jd,Ja,Jc,Ji,Jf,KG,Jg],[Jd,Ja,Jc,Ji,VJ,Je,Jg],[Jd,Ja,Jc,Ji,Zi,Je,Jg],[Jd,Ja,Ji,J4,Je,Jg],[Jd,Q4,Jb,Jc,Jf,Jh,Jg],[Jd,Jy,Jb,Jr,Jc,Jf,Je,Jh],[Jd,Jy,Jb,Jc,Jf,Jh,Jg],[Jd,Kb,Jb,Jc,Jf,Jh,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 170) (nx := stop_x_6) (decHints stop_P 957 [0x7ab3ab00b30a02df,0x16f3020214740cb0,0xcb63cb4cb4701202,0x19f0b310bf343abf,0x010b30b30b709af7,0x3bb4cb30b40b19f3,0x19f0b30b0c1df33d,0x0ab04340340cb0b3,0x020779f7b0b1d0df,0xf7b0b70b7690df7b,0xb1405b07c4b7fb79,0xac1df51cb500b705,0xcbf527f10b3ba1f9,0xf020201b01508b02,0xbfaf5b7e1df77fbb,0xbf05f0af037f5b10,0x05b7005ffb5b07cc,0x7c05f95f0355b1bf,0x07dbf5024fb59020,0x0352bf4130734f74,0x3547f310b31702df,0x023765f07b7de1df,0x07b05fe1df207c7b,0x505029f7cfb5fb04,0x34f7407507ceb353,0x17c5a6f101010107,0x7b13b7b17b191ab4,0x3b053b7b163b103b,0x05c063b186f04030,0x1917b16510eb7b04,0xf07b34f021018b19,0x03b7b13b1077c77b,0x013b9b0df3bab23b,0xf203bdb03b23b03b,0x5fb13b5c31c2931d,0xb510b706feb462f0,0x531c51eb300b353d,0x1df2104fb4f0df53,0x02df7c4dbc81df3f,0xb4b1702df67f0536,0x07db505c54073100,0x5c05c54045450db7,0x0dffb503b53b4eb0,0x195417505297f5be,0x00b7b519545417eb,0x7b04b7b9fb570b7b,0x91dc42cb75cb704b,0x40541254130ac103,0x202df5651a1f0121,0xb030b70b00b71402,0x8b0b31b51b575050,0x2123cb7c3452cb1b,0x1575cb5156d5310b,0x5f0b752cb1b010b2,0x1df584f0b8bcb1b4,0xf94fabf3151b547e,0xdfdb135ce1df3577,0x1b5151c8f5cb5302,0xfcb351cb3d9fcb75,0xb31531cb13cbdcfb,0xb200b73135502dfd,0x0b2535310b52cb2c,0x9310b21575210bcb,0x311c57521f15db6d,0x10b215751c5db6d9,0x1df5af59f11b8b1b,0xb148b126f8b7afbf,0xebf6af87f21b28b1,0x31f5f31b124aaf21,0xf0bcb0b1a4f0b730,0x10b3bbf5c3f0b3fb,0xd51df01302dfdb53,0x104b52068f7c3052,0xfb13b53517b02520,0x55b5315ab5352514,0x5297f51029f50dbf,0xfaf4b5255c1aabeb,0x35f9f3505075feb5,0x5053535d4f753535,0x4b05314b0548f153,0xfeb5d8fe3f5ac505,0x90df5a9fe3fcbf38,0x7f6d17fe3f1a5f58,0xacf890dfe3f509f5,0xb1a9f6de3f5de1df,0x3598f890df6dbafe,0xebab542af890df15,0x51050c4feb5e8f4b,0x179f01fdabeb256d,0x1385ac13017c578f,0x02df0b30b345ac10,0x602df7c152130b35,0xf0dffe1df7bfb7b0,0x38bf2ab7b20b6f2a,0x2e6f37b323702df2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 651 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[33686018,Jd,Ja,Jb,Jc,Jf,Je],[Ks,Jk,Jd,Ja,Jb,Jc,Je],[Ks,JE,Jd,Ja,Jb,Jc,Je],[Ks,JC,Jd,Ja,Jb,Jc,Jf,Je],[Ks,JH,Jd,Ja,Jb,Jc,Jf,Jh],[Ks,JB,Ja,Jb,Jc,Jf,Je],[Ks,Jd,Ja,Jb,Jc,JM,Jf,Je],[Ks,Jd,Ja,Jb,Jc,Jf,Jh],[Ks,Jd,Ja,Jb,Jc,VJ,Je],[Ks,Jd,Ja,Jc,Ji,Jf,Je,Jg],[KB,Jl,Jd,Ja,Jb,Jc,Je,Jg],[KB,Jk,Jd,Ja,Jb,Jc,Je,Jg],[KB,JU,Jd,Jb,Jc,Jf,Je],[KB,Jj,Jd,Ja,Jb,Jc,Jf,Je,Jg],[KB,JB,Jd,Ja,Jb,Jc,Jf,Je],[KB,Jd,Ja,Jc,Ji,Jf,Je,Jg],[KU,Jl,Jd,Ja,Jb,Jc,Je,Jg],[KU,Jk,Jd,Ja,Jb,Jc,Je,Jg],[KU,Qn,Jd,Ja,Jb,Jf,Je],[KU,JU,Jd,Ja,Jb,Jc,Jf,Je],[KU,Jd,Ja,Jb,Jc,Jf,Jh],[252448524,Jd,Ja,Jb,Jc,Jf,Je],[J3,Jl,Jn,Ja,Jb,Jc,Je],[J3,Jk,Jd,Ja,Jb,Jc,Je],[J3,Jk,Jd,Ja,Jb,Jc,Je,Jh],[J3,JG,Jd,Ja,Jb,Jc,Je],[J3,JQ,Jd,Ja,Jb,Jc,Jf,Je],[J3,Jo,Jd,Ja,Jb,Jc,Jf,Je],[J3,Jn,Jd,Ja,Jb,Jc,Jf,Jg],[J3,Jv,Ja,Jb,Jc,Jf,Je],[J3,Jd,Ja,Jb,KF,Jc,Jf,Je],[J3,Jd,Ja,Jb,Jc,Ji,Jf,Je],[J3,Jd,Ja,Jb,Jc,Jf,Jg],[J3,Jd,Ja,Jb,Jc,Vc,Je],[581575338,Jd,Ja,Jb,Jc,Jf,Je],[Qi,Jk,Jd,Ja,Jb,Jc,Je,Jh],[Qi,JQ,Jd,Ja,Jb,Jf,Je],[Qi,Jo,Jd,Ja,Jb,Jc,Jf,Je],[858796848,Jd,Ja,Jb,Jc,Jf,Je],[2292877482,Jd,Ja,Jb,Jc,Jf,Je],[2728567458,Jd,Ja,Jb,Jc,Jf,Je],[2829625512,Jd,Ja,Jb,Jc,Jf,Je],[VM,Jd,Ja,Jb,Jq,Jc,Jf,Je],[VM,Jd,Ja,Jb,Jc,Jf,Jh],[QH,J8,Ja,Jb,Jc,Jf,Je],[QH,Jd,Ja,Jb,Jc,Jf,Je],[QH,Jd,Ja,Jb,Jc,Jf,J7],[2861083272,Jd,Ja,Jb,Jc,Jf,Je],[VN,JA,Ja,Jb,Jc,Jf,Je],[VN,Jd,Ja,Jb,Jc,Jf,Je],[XA,Jk,Jd,Ja,Jb,Jc,Je],[XA,JD,Jd,Ja,Jb,Jc,Je],[Jt,Jk,JO,Jd,Ja,Jb,Jc,Je],[Jt,Jk,Jx,Jd,Ja,Jb,Je],[Jt,Jk,Jd,Qv,Ja,Jb,Jc,Je],[Jt,Jk,Jd,Ja,Qx,Jb,Jc,Je],[Jt,Jk,Jd,Ja,Jb,Jq,Jc,Je],[Jt,Jk,Jd,Ja,Jb,Jc,Jh],[Jt,Jk,Jd,Ja,Jb,Jc,Jg],[Jt,Jk,Jd,Ja,Jb,Ji,Je],[Jt,Kp,Jd,Ja,Jb,Jc,Je],[Jt,Ql,Jd,Ja,Jb,Jc,Je],[Jt,JG,Jd,Ja,Jb,Jc,Jh],[Jt,JE,Jd,Ja,Jb,Jc,Jg],[Jt,JC,Jd,Ja,Jb,Jc,Jf,Jg],[Jt,JQ,Jd,Ja,Jb,Jc,Jf,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 829 [0x52df0260802c212f,0x0bb340f03030308a,0x155c103509030303,0x20520978b070358b,0x3237374210f70df5,0x2090396036570390,0x1969065202153520,0x56057961b91b9492,0x30903bb0303040f9,0xb4e3df05b03aeb10,0x31c0531c505309c0,0x3192c7f122f1df7b,0x2df73b52df121374,0x4f3131d11d114f83,0x294f2df3971f5314,0x0204b143df131c4c,0x8f880df3531c5ad6,0x4f7093214a3f32c1,0xb137bf70df71c303,0xf015b1397b18f747,0x2f12dd3df1a1d73d,0xa3f50c10b5e3df19,0x71f35145021df1eb,0x4b0135b7b31c52c5,0xdf01c651c93c2f7b,0x53503f30130b1932,0x9a9f92dfa95d35d3,0x93030135c1c37b13,0xa91b441f431c36f3,0x2a4a648424945494,0x26013e1df061b0bb,0x2df0608c52df91f0,0x52df31f13f0701c3,0x526072f5045651bd,0x24690701d62df28b,0x235290508b151025,0x9252db2cc2df90f5,0x0767fb60e2df02c5,0x73df0677c291f079,0x90f532173df09521,0xdf55b070902693df,0xdf50108eb1eb11d3,0x4f52545b0e2f1fa3,0x796a91969013f7c5,0xdf231f954f83f905,0x04b720952bb01693,0xb01b260952b6084b,0xf9b29b85c9f20150,0x52129bb92df21a2d,0xf252db2e0fdc2df2,0x129b52f262820252,0x4107083f2b022c02,0x3df47b4342414205,0x2b0b945464941b79,0x2b56f02b01243df0,0x2b90952b01893df0,0x2b0b2b94d1993df9,0x24d1024eb4d9cf95,0xf042f042f1743df0,0x42f042f102042f66,0x4dc3cb030309094d,0xf547304313cb0303,0xb74f303030724f33,0x43f04303470318b0,0x302373470430b127,0x40f616dcb3f57235,0x3fd1f564f0276164,0xf74f25f564723f6d,0x050363a31f382fb3,0x13f31376fb7fb3f3,0xd25f34d34d34d34d,0x3030313203276f34,0x564f21b29235f34d,0x90503933d39345f2,0x4f5c375c958b84f3,0x945205c37978b35a,0x052065f2508bab92]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jt,Jx,Jd,Ja,Jb,Jc,Jf,Jh],[Jt,Qo,Jd,Ja,Jb,Jc,Jf,Je],[Jt,Jo,Jd,Ja,Jb,Jc,Jf],[Jt,Jo,Jd,Ja,Jb,Jc,Jf,Jh],[Jt,JT,Jd,Ja,Jb,Jc,Jf,Jg],[Jt,JU,Jd,Ja,Jb,Jc,Jf],[Jt,J8,Ja,Jb,Jc,Jf,Je],[Jt,JA,Ja,Jb,Jc,Jf,Je],[Jt,Jv,Ja,Jb,Jc,Jf,Jh],[Jt,JB,Ja,Jb,Jc,Jf,Jg],[Jt,Jd,JP,Ja,Jb,Jc,Jf,Jg],[Jt,Jd,Ja,Jb,QA,Jc,Jf,Je],[Jt,Jd,Ja,Jb,Kc,Jc,Jf,Je],[Jt,Jd,Ja,Jb,Kd,Jc,Jf,Je],[Jt,Jd,Ja,Jb,JL,Jc,Jf,Jh],[Jt,Jd,Ja,Jb,Jc,JM,Jf,Jg],[Jt,Jd,Ja,Jb,Jc,Ji,Jf,Jh],[Jt,Jd,Ja,Jb,Jc,Jf,J7],[Jt,Jd,Ja,Jb,Jc,Jf,Ke],[Jt,Jd,Ja,Jb,Jc,Jf,K6],[Jt,Jd,Ja,Jb,Jc,Jf,Jw],[Jt,Jd,Ja,Jb,Jc,Vd,Je],[Jt,Jd,Ja,Jc,Ji,Jf,Jg],[J5,Jk,Jx,Jd,Ja,Jb,Je],[J5,Jk,Jd,Ja,Jb,Ji,Je],[J5,QQ,Jd,Jb,Jc,Jf,Je],[J5,Jj,Jd,Ja,Jb,Ji,Jf,Je],[J5,JA,Jd,Ja,Jb,Jc,Jf,Je],[J5,JA,Ja,Jb,Jc,Jf,Je],[J5,JD,Jd,Ja,Jb,Jc,Je],[J5,Jd,Ja,Jb,Jr,Jc,Jf,Je],[J5,Jd,Q4,Jb,Jc,Jf,Je],[J5,Jd,KQ,Jb,Jc,Jf,Je],[J5,Jd,Jy,Jb,Jc,Jf,Je],[3438202094,Jd,Ja,Jb,Jc,Jf,Je],[3469659854,Jd,Ja,Jb,Jc,Jf,Je],[3486306252,Jd,Ja,Jb,Jc,Jf,Je],[4006407884,Jd,Ja,Jb,Jc,Jf,Je],[Vj,Jd,Ja,Jb,Jc,Jf,Je],[Qj,JT,Jd,Ja,Jb,Jc,Jf,Je],[Qj,Jd,Ja,Jb,Kc,Jc,Jf,Je],[Qj,Jd,Ja,Jb,Jc,Jf,Je],[4177066232,Jd,Ja,Jb,Jc,Jf,Je],[KH,Jj,Jd,Ja,Jb,Jc,Jf,Je],[KH,Jd,Ja,Jb,Jr,Jc,Jf,Je],[KH,Jd,Ja,Jb,Jc,Jf,Je],[4243651824,Jd,Ja,Jb,Jc,Jf,Je],[K8,Jl,Jd,Ja,Jb,Jc,Je],[K8,Jk,Jd,Ja,Jb,Jc,Je],[K8,Jj,Jd,Ja,Jb,Jc,Jf,Je],[K8,Jd,Ja,Jb,Jc,Jf,Jh],[K8,Jd,Ja,Jb,Jc,Jf,Jw],[JK,Jl,Jn,Ja,Jb,Jc,Je],[JK,Jl,Jd,Ja,Jb,Jq,Jc,Je],[JK,Jl,Jd,Ja,Jb,Jc,Jh],[JK,Jk,Jd,Ja,Jb,Jq,Jc,Je],[JK,Jk,Jd,Ja,Jb,Jc,Jh],[JK,JG,Jd,Ja,Jb,Jc,Jh],[JK,JQ,Jd,Ja,Jb,Jf,Jh],[JK,JH,Jd,Ja,Jb,Jc,Jf,Jh],[JK,Jo,Jd,Ja,Jb,Jc,Jf,Jh],[JK,QP,Jd,Ja,Jb,Jc,Jf,Je],[JK,JD,Jd,Ja,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 734 [0xdb4fb0df1020412f,0xeb212074feb540eb,0x2390fdb232c52db4,0x782f90f5257fb0df,0x523d9f2ebdb2c752,0x3086f521045f290f,0x4d31c23204b207b0,0x6a4f02b0108b72b2,0x821df0821df105b0,0xf252920821dfc3f0,0x5f1c905039323fd9,0x0328f7075c903035,0x705257504b252309,0xdb690df97570b74d,0xb86f524b12010212,0x28f502b4b04b7074,0x64f0652492924b97,0x0b7b3565207b1525,0x55bc3f55b15b9515,0x5feb5025252b545b,0xd198b72b935feb22,0x4d94f952b0b2b8b4,0x92b331dfab92c2b9,0xb04b033f9fb0df2b,0x9fb0df2620952b92,0xf5b032b032b0bb3f,0xf5bb7f5b15bb7f54,0x0fb7f35380fb7f55,0x4f80f05bb7f376f8,0x3179b1704741d148,0x5b412102f43102f1,0x15b14345b1913df4,0x105b012015b0145b,0x101dc0df15b01420,0xfb4f19b10543df13,0x76464710b101dc0d,0x04155b1251251414,0xf42431c74b45b125,0x21209c214b14b4b1,0x454941424a2a231c,0x2b331df091983f2b,0x10c4f331df85f83f,0x2121020101901010,0x0201ebf9f51eb210,0xdf9052f29052f0b9,0x1212e9f952f21c81,0x0fb342f42105b42f,0xb9d4ffb9042f5c7b,0xf62ffb058f5c0fb5,0x42ffbeb505b1293d,0x0af505b5fb5fb5fb,0x19295b55b948ffb9,0x5b905042f5b9042f,0xdf261791796f942f,0x12171d1727121fe1,0x2193f12121014212,0x4272126272126121,0x7b2121204014e1df,0x646ab1b49f427b14,0x5140b5195f4a6f21,0xfb6f41bd32df4514,0x62dfab9b4549b678,0xf929ab56ab6ab1be,0xb28b49bc92df792d,0xf04932f195f91518,0x0588f40aeb515a2d,0x518c2df520f95401,0x2cebdb60f02020f9,0x2452f52c268fa6f9,0x00b4242db2452f0b,46091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[JK,Jv,Jd,Ja,Jb,Jc,Jf,Jh],[JK,Jd,YJ,Jb,Jc,Jf,Jh],[JK,Jd,Ja,KQ,Jb,Jc,Jf,Je],[JK,Jd,Ja,Jb,J2,Jc,Jf,Jh],[JK,Jd,Ja,Jb,KA,Jc,Jf,Je],[JK,Jd,Ja,Jb,0xfcfcfcfcf0fcf0fc,Jc,Jf,Je],[JK,Jd,Ja,Jb,Jq,Jc,Jf,Jh],[JK,Jd,Ja,Jb,JL,Jf,Jh],[JK,Jd,Ja,Jb,Jc,Jf,Ke],[JK,Jd,Ja,Jb,Jc,Jf,KG],[JK,Jd,Qw,Jb,Jc,Jf,Jh],[Vk,Jl,Jd,Ja,Jb,Jc,Je],[Vk,JH,Jd,Ja,Jb,Jc,Jf,Je],[Vk,Jd,Ja,Jb,Jc,Jf,Jh],[K9,Jl,Jd,Ja,Jb,Jc,Je],[K9,Jn,Jd,Ja,Jb,Jc,Jf,Je],[K9,JS,Jd,Ja,Jb,Jc,Jf,Je],[K9,Jd,Ja,Jb,Jc,Jf,Jh],[Jp,JC,Jj,Jd,Ja,Jb,Je],[Jp,Jx,Jd,Ja,Jb,Je],[Jp,Jn,Jj,Ja,Jb,Jc,Je],[Jp,Jn,Ja,Jb,Jc,Je],[Jp,Jj,Jd,Ja,Jb,Jq,Jc,Je],[Jp,Jj,Jd,Ja,Jb,Jc,Je,Jh],[Jp,Jj,Jd,Ja,Jb,Jc,Je,Jg],[Jp,Jj,Jd,Ja,Jb,Ji,Je],[Jp,Jd,Ja,Jy,Jb,Jc,Je],[Jp,Jd,Ja,Jb,Jr,Jc,Je],[Jp,Jd,Ja,Jb,Jq,Jc,Je],[Jp,Jd,Ja,Jb,Jc,Je,Km],[Jp,Jd,Ja,Jb,Jc,Je,Jh],[Jp,Jd,Ja,Jb,Jc,Je,Jg],[Jp,Jd,Ja,Jb,Ji,Je],[XB,J8,Ja,Jb,Jc,Je],[0x0000aa880000aa88,J9,Jd,Ja,Jb,Jc,Je],[KC,JA,Jd,Ja,Jb,Jc,Je],[KC,JA,Ja,Jb,Jc,Je],[QJ,Jv,Jd,Ja,Jb,Jc,Je],[QJ,Jd,Ja,Jb,Jc,Je,Jh],[KO,JB,Jd,Ja,Jb,Jc,Je],[KO,Jd,Ja,Jb,Jc,Je,Jg],[KI,JJ,Jd,Ja,Jb,Jc,Je],[KI,JJ,Ja,Jb,Jc,Je],[Jl,XI,Jn,Ja,Jb,Jc,Je],[Jl,JC,Jd,Ja,Jb,Jc,Je,Jg],[Jl,JQ,Jd,Ja,Jb,Jc,Je,Jh],[Jl,Qa,Jn,Ja,Jb,Jc,Je],[Jl,Jx,Jn,Ja,Jb,Jc,Je],[Jl,Jx,Jd,Ja,Jb,Jc,Je,Jh],[Jl,Qo,Jd,Ja,Jb,Jc,Je],[Jl,Jo,Jd,Ja,Jb,Jc,Je],[Jl,Jo,Jd,Ja,Jb,Jc,Je,Jh],[Jl,X3,Jd,Ja,Jb,Jc,Je],[Jl,Vq,Jn,Ja,Jb,Jc,Je],[Jl,Jn,JT,Ja,Jb,Jc,Je],[Jl,Jn,Ja,Jb,Jq,Jc,Je],[Jl,Jn,Ja,Jb,Jc,JM,Je],[Jl,Jn,Ja,Jb,Jc,Ji,Je],[Jl,Jn,Ja,Jb,Jc,Je,Jh],[Jl,Jn,Ja,Jb,Jc,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 866 [0x52bb63df492b412f,0x068f7b026ab41506,0xb7b2490b549490b2,0x0b40b4088f347b30,0x40241210db40b4a5,0x12120b7b0b40b10b,0x9a93df454eb1217b,0x494541b408f49454,0xb4940b9041bb93df,0x324248c142490b50,0x024542642454eba0,0xb0df12920b15b14b,0xf5b198f5b8c198c6,0x04540b08c6b0dfc6,0x07b98f010157b07b,0x07b5b91fc102520b,0xb1a95b08f4763df9,0xb1c6f99b08f5b7b5,0x50f82d49199b08f0,0xbd871f0df7878764,0xb03a5f1e4fbd8bb8,0x12af3af464141b0b,0x1b0760bb1b0c5f40,0x3df720e6fe4fd5f1,0x29af414aaf141241,0x065af1741ab0df41,0x23dfe23df42513df,0xf2046107f01bcafd,0xcf40bcf9a1df4bc8,0x8f5af16af7af0403,0x6613df3618c1af0a,0xd0f01b8f0f23df30,0x3cf4b030e5f30baf,0x8af035af106af760,0x8101df8c850f8101,0x317f87d0f1f6f8bb,0xb4a0dfbbd0fc5fbb,0xc8afd0f07af18c7b,0xfccf4163af411f48,0x6f43c8f42d1aafca,0x83f0df8bb82b8f1f,0xcfbbd0f0d0f2afbb,0xaffb1aaf3b14d0fd,0xafd0f8bb007f1784,0xd170d4ffbe5f3b3b,0x8c03cf06010f4f10,0xf17f01c8f039af40,0xdfdc90f1b61b01e5,0x161b61b6cc3dfdc3,0x1f4f2153f6a5ff5f,0x80f3101046d6fb5f,0x53f31e6fec3df3ac,0x2f01306fc2f31f4f,0xfd5fbb38cacbbacc,0xc06fac83f5f1bbd0,0x1df12b08c12c0df8,0x128c102450f0603c,0x0f1b0bf050f06024,0xb0d0f0d0fbb0bb0d,0xfafecf5c1df08c1b,0xbb0d0f016f10d0f1,0x70201023dc653df0,0x7f612621b9ac1df0,0xdf08b120abfcf212,0xf0306030612bf353,0xbf3137f6ba3df31b,0xf08b1014bf3147f3,0x0601f8f01be8f050,0xfd8f08c16014b061,0xf101057f13d1df5b,0x1ed01b02d3cf8c3c,0x1df5c8b18b316102,0x1ebf91ef1df8b1ce,0x1b18b121b1612173,0x2b9c02095f2128b4,0xba5f07401e4f0270,0xc7f044b121049214,0xd6f90f1214101410,0xc08bf10ad1df212c,0xf22c121c7f2367f2,0x2c12010290ffcfb5,0x1dfa6f219bf2c7f2,0xabf02d0104b101fd,0x022b27a60df7e1df,0x2122d1b12121012b,0x0a60df40bb1bd5f1,0xf1077f102b1409f1,0x2119f61261b61b98,0x1b37fe6f6120467f,0x19f61707091f6076,0x101077fa60df2121]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jl,Jn,Ja,Jb,Jc,Je,KN],[Jl,QO,Ja,Jb,Jc,Je],[Jl,JT,Jd,Ja,Jb,Jc,Je,Jg],[Jl,QQ,Jd,Ja,Jb,Jc,Je],[Jl,JU,Jd,Ja,Jb,Jc,Je],[Jl,Yb,Jd,Ja,Jb,Jc,Je],[Jl,QX,Ja,Jb,Jc,Je],[Jl,J8,Ja,Jb,Jc,Je],[Jl,JA,Ja,Jb,Jc,Je],[Jl,Qt,Ja,Jb,Jc,Je],[Jl,JJ,Ja,Jb,Jc,Je],[Jl,Jd,JP,Ja,Jb,Jc,Je,Jg],[Jl,Jd,Ja,Qw,Jb,Jc,Je],[Jl,Jd,Ja,YL,Jb,Jc,Je],[Jl,Jd,Ja,Jb,VE,Jc,Je],[Jl,Jd,Ja,Jb,J2,Jc,Je],[Jl,Jd,Ja,Jb,QA,Jc,Je],[Jl,Jd,Ja,Jb,Kc,Jc,Je],[Jl,Jd,Ja,Jb,Kd,Jc,Je],[Jl,Jd,Ja,Jb,JL,Jc,Je,Jh],[Jl,Jd,Ja,Jb,Jc,JM,Je,Jg],[Jl,Jd,Ja,Jb,Jc,Ji,Je,Jh],[Jl,Jd,Ja,Jb,Jc,Je,J7],[Jl,Jd,Ja,Jb,Jc,Je,Ke],[Jl,Jd,Ja,Jb,Jc,Je,Zt],[Jl,Jd,Ja,Jb,Jc,Je,Vf],[Jl,Jd,Ja,Jb,Jc,Je,K6],[Jl,Jd,Ja,Jb,Jc,Je,Jg,Jw],[Jl,Jd,Ja,Jb,Jc,Je,Jg,QG],[Jl,Jd,Ja,Jb,Jc,Je,Jw],[Jl,Jd,Ja,Jb,Jc,J7],[Jl,Jd,Ja,Jb,Jc,Jh,Jg],[Jl,Jd,Ja,Jc,Ji,Je,Jg],[0x0000eecc0000eecc,Jd,Ja,Jy,Jb,Jc,Je],[KW,Jd,Ja,Jb,Jr,Jc,Je],[KD,Jd,Ja,Jb,JL,Jc,Je,Jh],[KD,Jd,Ja,Jb,Jc,Je,Jh],[Qk,Jd,Ja,Jb,Jc,Je,Jg],[Jk,Qa,Jd,Ja,Jb,Jc,Je],[Jk,XU,Jd,Ja,Jb,Jc,Je],[Jk,JH,Jd,Ja,Jb,Jc,Je,Jh],[Jk,0x0a0aff0a0a0aff0a,Jd,Ja,Jb,Jc,Je],[Jk,Jx,Jn,Jd,Ja,Jb,Je],[Jk,Jx,JS,Jd,Ja,Jb,Je],[Jk,Jx,JD,Jd,Ja,Jb,Je],[Jk,Jx,Jd,Qv,Ja,Jb,Je],[Jk,Jx,Jd,Ja,Qx,Jb,Je],[Jk,Jx,Jd,Ja,Jb,Jc,Je,Jh],[Jk,Jx,Jd,Ja,Jb,Je,Qg],[Jk,Jx,Jd,Ja,Jb,Je,Jh],[Jk,Jx,Jd,Ja,K0,Je],[Jk,Jo,Jd,Ja,Jb,Jc,Je],[Jk,Jo,Jd,Ja,Jb,Jc,Je,Jh],[Jk,VW,Jd,Ja,Jb,Jc,Je],[Jk,Jn,Jj,Ja,Jb,Jc,Je],[Jk,Jn,Jd,Ja,Jb,Jc,Je,Jh],[Jk,Jn,Jd,Ja,Jb,Jc,Je,Jg],[Jk,Jn,Jd,Ja,Jb,Ji,Je],[Jk,Qb,Jd,Ja,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 797 [0x12b2e1df061b012f,0x397f14b0bbf12b80,0x09f28c27b0101010,0x132028c323121216,0x1f1b4b2162e1df03,0x2f201df0a60df2bc,0x0f0ce1df12b8b8cf,0x502dfde1df08cbbd,0x5b29f10e21df109f,0xcf612b61b8ce21df,0xf602df3f1df08c63,0x68c6101039f12e1d,0xf03202dfbbf734b0,0x1241213026f90387,0x1212712142428142,0x120b14e1df5b80b2,0x5b15b849f5b82cbf,0xc8c0ebf1031df1cb,0x97f101fdbf101f1c,0x2df12b8ccc81df10,0xdf124b021b026f20,0x217f1df8f1df0bf1,0x16131202421fd1df,0xf5f10b1491321012,0x29f15b1e2f1e2f1b,0x1fbf5b101211b15b,0xdf1c6f912188f1df,0xb8b1b9129f1dfaf1,0xebf918b1ef1df912,0x331df1b98c6bf0b1,0x04b1414142cc7f2b,0x61f1df04b160f1df,0x126f87f02b60bc01,0x31321cac247f1c30,0x191201932c2302df,0x5f1df7b1c3bb0df3,0xf206b0df9c2f3013,0x0df1202c7f2628f4,0x7bf59f12b1b8c10e,0xf61b3bf27f53f68c,0xffbfc7f312316119,0x7f1494317f1df29b,0xbf80f06fc2f80f1c,0xbf5bc2f5bc2f77f4,0x2f0c2f303302df1f,0x2d142124623d05bc,0xd0fab880f8bb2427,0x2df51abd0fbbd0f0,0x0f8351c02dffb1d0,0x48fe02df50f02dfd,0x0194504ca3df5020,0x9663df1b4512df24,0x064fdc4303021f1b,0xdf812df1dc1b4b03,0x12df21712dfdc312,0x310104dc412df516,0xa12df313d60dfac9,0x3b12dff1f31912df,0x070b70b070701c01,0xf0a0f032316a2df5,0x70b70b3507030340,0x3f70717074b7e4f0,0xb434702b2df78bd6,0xff12dfd12df7bd4c,0xcb1cb7cb746f022d,0x41010446f1d4cb50,0xcb31010446f1d9b0,0xfa5f4280df1d3cb3,0x0146f122df1d1b2d,0xbe12df0cb58312df,0x6f9b44b2df5b2dfc,0x074f46f303101044,0xa2b2df871d010703,0x510bdb3122df1078,0x53e0f6c2dfd6f70b,0x5622df1d24f0db30,0x4f71222df71d0510,0xd24f1522df1d82f2,0x7c2dfb5f5db024f1,0x2df422df412df512,0x24f311ddb24f020d,0xdf53124f23322df5,0x41b0b51d622df722,0x0fc46414a01b0707,0x02640763e2df201b,0x074e2df3e6f04704,0x2df07070731f0a0f,0x052df7fcd5f70182,0x2df747fc13f73fca,0x6e2df41b0f2ffc82,117901195]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jk,Qb,Ja,Jb,Jc,Je],[Jk,0x2222ff222222ff22,Jd,Ja,Jb,Jc,Je],[Jk,QO,Jd,Ja,Jb,Jc,Je],[Jk,JT,Jd,Ja,Jb,Jc,Je,Jh],[Jk,JT,Jd,Ja,Jb,Jc,Je,Jg],[Jk,JU,Jd,Ja,Jb,Jc,Je],[Jk,JS,Jd,Ja,Jb,Jc,Je,Jg],[Jk,JS,Jd,Ja,Jb,Ji,Je],[Jk,QW,Jd,Ja,Jb,Jc,Je],[Jk,QX,Jd,Ja,Jb,Jc,Je],[Jk,J1,Jd,Ja,Jb,Jc,Je],[Jk,Jj,Jd,Ja,Jb,Jq,Jc,Je],[Jk,Jj,Jd,Ja,Jb,Jc,Je,Jh],[Jk,Jj,Jd,Ja,Jb,Jc,Je,Jg],[Jk,JD,Jd,Ja,Jb,Jc,Je,Jh],[Jk,JD,Jd,Ja,Jb,Ji,Je],[Jk,Qc,Jd,Ja,Jb,Jc,Je],[Jk,Qt,Jd,Ja,Jb,Jc,Je],[Jk,Jv,Jd,Ja,Jb,Jc,Je],[Jk,Jv,Jd,Ja,Jb,Jc,Je,Jh],[Jk,JB,Jd,Ja,Jb,Jc,Je],[Jk,Jd,JP,Ja,Jb,Jc,Je,Jg],[Jk,Jd,Qv,Ja,Jb,Jc,Je,Jg],[Jk,Jd,Qv,Ja,Jb,Ji,Je],[Jk,Jd,Ja,Qw,Jb,Jc,Je],[Jk,Jd,Ja,Qx,Jb,Jc,Je,Jg],[Jk,Jd,Ja,Qx,Jb,Ji,Je],[Jk,Jd,Ja,KQ,Jb,Jc,Je],[Jk,Jd,Ja,Jy,Jb,Jc,Je],[Jk,Jd,Ja,YR,Jb,Jc,Je],[Jk,Jd,Ja,Jb,VE,Jc,Je],[Jk,Jd,Ja,Jb,J2,Jc,Je],[Jk,Jd,Ja,Jb,K0,Jc,Je,Jh],[Jk,Jd,Ja,Jb,QC,Jc,Je],[Jk,Jd,Ja,Jb,Kc,Jc,Je],[Jk,Jd,Ja,Jb,KA,Jc,Je],[Jk,Jd,Ja,Jb,Jr,Jc,Je],[Jk,Jd,Ja,Jb,VG,Jc,Je],[Jk,Jd,Ja,Jb,Kd,Jc,Je],[Jk,Jd,Ja,Jb,0xfcfc00fcfcfc00fc,Jc,Je],[Jk,Jd,Ja,Jb,Y4,Jc,Je],[Jk,Jd,Ja,Jb,Jq,Jc,Je,Qg],[Jk,Jd,Ja,Jb,Jq,Jc,Je,Jh],[Jk,Jd,Ja,Jb,Jq,Jc,Je,Jw],[Jk,Jd,Ja,Jb,0xfcfcfffcfcfcfffc,Jc,Je],[Jk,Jd,Ja,Jb,JL,Jc,Je,Jh],[Jk,Jd,Ja,Jb,Jc,JI,Je],[Jk,Jd,Ja,Jb,Jc,JI,Je,Jh],[Jk,Jd,Ja,Jb,Jc,J4,Je],[Jk,Jd,Ja,Jb,Jc,Je,Xx],[Jk,Jd,Ja,Jb,Jc,Je,Ke],[Jk,Jd,Ja,Jb,Jc,Je,Xy],[Jk,Jd,Ja,Jb,Jc,Je,Vf],[Jk,Jd,Ja,Jb,Jc,Je,KG],[Jk,Jd,Ja,Jb,Jc,Je,Km]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 708 [0xf1b11f8d2df1b12f,0xdfa22df11b07fc0d,0x1df0b1b0922dfd12,0xfc44b74b80b70720,0x09b315131ae2df20,0xbe2dfce2df010101,0x15d1010103152df1,0x303a31d34c0df3a2,0x42df610f03df3031,0x0f22df10302cf309,0xdf1013d42df1fc17,0x40701b104b14bf22,0xa413df4210707070,0xdf4125214f32df14,0x513df460cf1a7de0,0xb952dfa23dfb23df,0xf4b442df20461501,0x1c0df40d22dfe22d,0x2df0cf11cf09b040,0xdf3613df0649b022,0x52dfa01a32df0c23,0x0df4b030642df302,0xd30cf101cfa4b01c,0x10b00b04671b2a35,0xc80f434030646323,0xcb40ba352df70b7a,0x1b4b0b44b04140b7,0x6953df0807070760,0xdf07060601e32df0,0xa53df01b432df532,0x0264601506e63df2,0x32df632df040623f,0x3df08020322df233,0x030603061b32dfb5,0x83df093df03732df,0x03a42df03452df1f,0xf17015d130742df5,0xdf0b922df730b121,0x0b131842df316b42,0xba22df7bb70b70b1,0xfe42df0ba552df10,0xb40b40b10b40b102,0x10b10b3cb130b130,0xf30b70b10b70b70b,0x11f4643a3837f51d,0xf42d1f32df952df4,0xb0a32df148d3442d,0x4f711f73ed834641,0x14b0b0340b814f11,0x02f0d32dfb22df0b,0xdf50b70b130b02f8,0xc990df9bf42df122,0x052df4740b10b31d,0x0a4d53df1c4f4043,0x9f108152dfa814b1,0xdf8bb02cf10d10de,0xdf514abba0a433f0,0x5078c22df62f1f32,0x42df53252dfa8bb0,0xdf4b7bd63f4b96f6,0xdf1452dfa87a7352,0x1711f70b70b70742,0x13230b842df552df,0x1238a3df21253cb3,0x25314f114f522df5,0x1522df5359a3df21,0xdf5026cf00b70b13,0x49b49b49b50b4ca3,0x070b1bcb1b0b8b1b,0x51b0b21bcb1b0b03,0x2031b0bdc1b21f0b,0xdf0b1b3030d1f0b0,0x2df1142df0b15e12,0xb30b31b0b422df04,0x0700b31342df0b3c,0xf24f431b9e53df1b,0x331df0530232df33,0x07014105424f1d1b,0x42df01bab3df0801,0xc0df6012cf942dfd,0x0df01442df035301,5975699466]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Jk,Jd,Ja,Jb,Jc,Je,Zv],[Jk,Jd,Ja,Jb,Jc,Je,K6],[Jk,Jd,Ja,Jb,Jc,Je,Kn],[Jk,Jd,Ja,Jb,Jc,Je,Jh,Zw],[Jk,Jd,Ja,Jb,Jc,Je,Jh,Jw],[Jk,Jd,Ja,Jb,Jc,Je,Zw],[Jk,Jd,Ja,Jb,Jc,Je,Jg,Jw],[Jk,Jd,Ja,Jb,Jc,Je,0xfffffffff0f0fff0],[Jk,Jd,Ja,Jb,Jc,Je,Jw],[Jk,Jd,Ja,Jb,Jc,Qg,Jg],[Jk,Jd,Ja,Jb,Jc,Kn],[Jk,Jd,Ja,Jb,Jc,Jh,Jg],[Jk,Jd,Ja,Jb,Ji,Je,Qg],[Jk,Jd,Ja,Jb,Ji,Je,Jh],[Jk,Jd,Ja,K0,Jc,Je,Jg],[Jk,Jd,Ja,Ji,Je,Jg],[Kp,JH,Jd,Ja,Jb,Jc,Je],[Kp,Jn,Jd,Ja,Jb,Jc,Je],[Kp,Jd,Ja,Jb,Jq,Jc,Je],[Kp,Jd,Ja,Jb,Jc,Je,Jh],[Kp,Jd,Ja,Jb,Jc,Je,Jg],[Ql,Jn,Jd,Ja,Jb,Jc,Je],[Ql,Jd,Ja,Jb,Jc,Je,Jh],[0x0000fffc0000fffc,Jd,Ja,Jb,Jq,Jc,Je],[0x0000ffff00008888,Jd,Ja,Jb,Jc,Je,KG],[0x0000ffff0000aa00,Jd,Ja,Jb,Jc,Je,Km],[0x0000ffff0000cc00,Jd,Ja,Jb,Jc,Je,K6],[JG,JN,Jd,Ja,Jb,Jc,Je],[JG,JN,Jd,Ja,Jb,Jc,Je,Jh],[JG,JQ,Jd,Ja,Jb,Jc,Je],[JG,JQ,Jd,Ja,Jb,Jc,Je,Jh],[JG,JH,Jd,Ja,Jb,Jc,Je],[JG,JH,Jd,Ja,Jb,Jc,Je,Jh],[JG,Jx,Jd,Ja,Jb,Jc,Je,Jh],[JG,Jo,Jd,Ja,Jb,Jc,Je],[JG,Jo,Jd,Ja,Jb,Jc,Je,Jh],[JG,Jn,Jd,Ja,Jb,Jc,Je],[JG,Jj,Jd,Ja,Jb,Jc,Je,Jh],[JG,Jv,Jd,Ja,Jb,Jc,Je],[JG,Jd,Ja,Jb,Jq,Jc,Je],[JG,Jd,Ja,Jb,JL,Jc,Je,Jh],[JG,Jd,Ja,Jb,Jc,JM,Je],[JG,Jd,Ja,Jb,Jc,Ji,Je],[JG,Jd,Ja,Jb,Jc,Ji,Je,Jh],[JG,Jd,Ja,Jb,Jc,Je,Jw],[JG,Jd,Ja,Jb,Jc,Je,Vi],[JG,Jd,Ja,Jb,Jc,Jh,Jg],[JE,JN,Jd,Ja,Jb,Jc,Je],[JE,JN,Jd,Ja,Jb,Jc,Je,Jg],[JE,JC,Jd,Ja,Jb,Jc,Je,Jg],[JE,Qn,Jd,Ja,Jb,Jc,Je],[JE,Jn,Jd,Ja,Jb,Jc,Je],[JE,Jn,Jd,Ja,Jb,Jc,Je,Jg],[JE,JT,Jd,Ja,Jb,Jc,Je,Jg],[JE,JU,Jd,Ja,Jb,Jc,Je],[JE,JS,Jd,Ja,Jb,Jc,Je,Jg],[JE,Jj,Jd,Ja,Jb,Jc,Je,Jg],[JE,JB,Jd,Ja,Jb,Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 887 [0xb1b060bc07bb012f,0x1b01742dfa42df09,0x0b40b721fdc21f0b,0xf12df0b1b0b0343f,0x0b1842df0b1b42df,0xf212150221f0b1b2,0x20bb3df042df612d,0xf51d34c3df20b21b,0x0b0721f0b1b1622d,0xdf912df3231cb1b6,0xf5313535c3df51c3,0x0df0bac1524f652d,0xff4f7cb30b10b3d6,0x10b28c12df39f53d,0xc3df6c3df0b242df,0x302b3f14f710cf73,0x105622df1d351302,0x752dfcb3cb393102,0xb11f163df1baccb6,0x1b8cf40b47cb3df1,0xc42df022dfe42df1,0xf42df263df53f70b,0x2df1cb5712df161d,0xb3fb3dfeb3dfcb14,0x312c3df313a12df1,0x32df332df311cf37,0x6140f732df331f54,0xd852df6d1d311d31,0xc11d145456722df1,0xfcb30b10b3cb70ba,0x3dff5f3cb752df02,0xf3102f9be11df136,0x0d3df0b10bac812d,0x5f02f9b3731fc3df,0x13f53532df632df2,0x2f1d9b1d3102f9b7,0x133d319b1d852df0,0x6f30b60b5df42df3,0x02f3d0b30b563df0,0x6e3dfb12df3752df,0xf02f5d822dff22df,0xdf3852df02f5d376,0x1b57070a5d71f652,0x261b9b2cb7a24070,0xf52df21062dfdc9b,0xf3a3b3df3ac6349b,0xb0701ba2a212062d,0xb3df1b2853df1b0a,0x35fdc9b3031b3df2,0x279b1d0b1be2f030,0x03cf6020912bb021,0x90981b0609090353,0x1b0910101bc82df0,0x0ab202ab11b02140,0x92df692df1816185,0x10362df1ab1b102d,0x2ab9120b2521b129,0xdc03256030702091,0x4312df0507032097,0x1854bab121091210,0xf2db5c2dffcf273f,0x0ebbc2df412df173,0x0510521921df0db2,0x921df71462df773f,0x921df12173f2345f,0x973f921252e0f152,0x254021b0ab0701b5,0x2df2090ab21501b0,0xf0ab0041dfab0656,0x462df21662df762d,0xdc653df06362df20,0x27a62df070201023,0xb94125242426cf21,0x18753dfac212cc8a,0x12862df1018ea3df,0xb10d0df70d0df106,0xfe2f7211b812df1e,0xf212962df101762d,0x501211b135050d0d,0xf62df591218072df,0x273f23d612df2121,0x916c62df2cc12120,0xf323191b712df27f,0x62dfa62df931662d,0x529072df73f9161b,0x101bd82df173f9ab,0x1f103090104b3910,0xf5c310b55c31913f,0xf51731913191772d,0x3e92dff1f381851d,0x237f0ab0701b3131,0x7b3070797397dc07,0x019103d72df107c1,0x3f1f390f2df37b01,0x372df172df313630,0x0309069107c272df,0xdf305c7b07c90301,0x0731df0103090e72,0x03472df10572df76,0xf353df06101672df,0x2df030603061c72d,167]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[JE,Jd,JP,Ja,Jb,Jc,Je,Jg],[JE,Jd,Ja,Jb,Jc,JM,Je],[JE,Jd,Ja,Jb,Jc,JM,Je,Jg],[JE,Jd,Ja,Jb,Jc,Je,Jw],[JE,Jd,Ja,Jb,Jc,Je,QG],[JE,Jd,Ja,Jb,Jc,Jh],[JE,Jd,Ja,Jb,Jc,Jh,Jg],[JE,Jd,Ja,Jc,Ji,Je,Jg],[QK,Jd,Ja,Jb,Jq,Jc,Je],[QK,Jd,Ja,Jb,Jc,Je,Jh],[QK,Jd,Ja,Jb,Jc,Je,Jg],[QK,Jd,Ja,Jb,Jc,Je,Jw],[Vm,JH,Jd,Ja,Jb,Jc,Je],[Vm,Jn,Jd,Ja,Jb,Jc,Je],[Vm,Jd,Ja,Jb,Jq,Jc,Je],[XH,Jd,Ja,Jb,Jc,Je,Jh],[0x0000ffff0000fff0,Jd,Ja,Jb,Jc,Je,Jg],[VP,Jo,Jd,Ja,Jb,Jc,Jf,Je],[JN,Jx,Jd,Ja,Jb,Jf,Je,Jh],[JN,Jo,Jd,Ja,Jb,Jc,Jf,Je],[JN,JU,Jd,Ja,Jb,Jc,Jf,Je],[JN,Jd,JP,Ja,Jb,Jf,Je,Jg],[JN,Jd,Ja,Jb,K3,Jf,Je],[JN,Jd,Ja,Jb,Kd,Jf,Je],[JN,Jd,Ja,Jb,JL,Jf,Je],[JN,Jd,Ja,Jb,JL,Jf,Je,Jh],[JN,Jd,Ja,Jb,Jc,Jf,Je,Ke],[JN,Jd,Ja,Jb,Jc,Jf,Je,Jw],[JN,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[0x00aa00aa0aaa0aaa,Jd,Ja,Jb,Jc,Jf,Je],[VQ,Jd,Ja,Jb,Jc,Jf,Je],[VQ,Jd,Ja,Jb,Jc,Jf,Je,Jh],[0x00aa00aa88aa88aa,Jd,Ja,Jb,Jc,Jf,Je],[0x00aa00aacceeccee,Jd,Ja,Jb,Jc,Jf,Je],[JC,Jj,Jd,Ja,Jb,Jr,Jf,Je],[JC,Jj,Jd,Ja,Jb,Jf,Je,Km],[JC,Jj,Jd,Ja,Jb,Jf,Je,Jg],[JC,JB,Jd,Ja,Jb,Jc,Jf,Je],[QL,VR,Jd,Ja,Jb,Jf,Je],[QL,Jd,Ja,Jb,Jc,Jf,Je,Jw],[Vn,Jd,Ja,Jb,Jc,Jf,Je,Ke],[JQ,Jx,Jd,Ja,Jb,Jf,Je,Jh],[JQ,Jo,Jd,Ja,Jb,Jc,Jf,Je],[JQ,Jj,Jd,Ja,Jb,Jf,Je,Jh],[JQ,Jv,Jd,Ja,Jb,Jc,Jf,Je],[JQ,Jd,Ja,Jb,Jc,Jf,Je,Jw],[JQ,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[Qn,Jd,Ja,Jb,Jc,Jf,Je,Jw],[Qn,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[0x00ff00ff00fc00fc,Jd,Ja,Jb,Jc,Jf,Je,Jw],[Qa,J1,Ja,Jb,Jc,Jf,Je],[0x020a020a020a020a,Jd,Ja,Jb,Jc,Jf,Je],[0x02aa02aa02aa02aa,Jd,Ja,Jb,Jc,Jf,Je],[0x0303030303000300,Jd,Ja,Jb,Jc,Jf,Je],[XR,Jd,Ja,Jb,Jr,Jc,Jf,Je],[0x080a080a080a080a,Jd,Ja,Jb,Jc,Jf,Je],[0x08aa08aa08aa08aa,Jd,Ja,Jb,Jc,Jf,Je],[VS,Jd,Ja,Jb,Jc,Jf,Je,Jh],[XT,J8,Ja,Jb,Jc,Jf,Je],[XT,Jd,Ja,Jb,Jc,Jf,Je],[0x0a080a080a080a08,Jd,Ja,Jb,Jc,Jf,Je],[XU,JD,Jd,Ja,Jb,Jc,Je],[XV,Jd,Ja,Jb,Jc,Jf,Je],[0x0a0a0a0a02020202,Jd,Ja,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 838 [0x1913f72df74b712f,0xfabbcab5c0130903,0x291317b09101da3d,0x12df947f1913517b,0xc0df71472df711f9,0xac0dfd90df16909a,0x91909082dfd90df3,0x91613b72df101cc1,0x111faa3df453df1b,0xf6169872dfab71b6,0x12df93bf19abd90d,0x2df931572df3731a,0x72df91616a72df97,0x182dfd90df372df1,0xbf09d90df19ab569,0xb12dff1f31553df4,0xdff1f10300b460df,0xb3ab384fbd0df672,0x51182dfbd0dff1fa,0xf1f30272df3082df,0x21273d0bd0dff1f0,0x120ab273f261b21b,0x2df39373f136ac93,0x273f26c12df21928,0x0ab0701b67070120,0x9b261b9b214fa7a7,0xc6329b382df91dc9,0xc105a0ba3939a36a,0xf52c4c2df3c2df52,0xe0fec2df2d2df120,0xb1db3b57d0df20f1,0xb482df582df1eb1e,0x2df1addb57d0df1e,0x451451450418543b,0xdb2ce0ffc2df12c1,0xc321214212c12c10,0x82df104b12310211,0x4782df7a8a4714b7,0x529b4954b682df40,0x2c42331df1b5ab4a,0x17b3df2521054941,0x3df1614210521452,0x345458b3df654c7e,0x3cc834156d310761,0x2df40cc1b4041434,0x4202421b54b24b88,0x14b14b201ab45040,0x73b42533df3b45b4,0xf0df46b3ba42f0df,0xb5c088b3bf82df42,0xa0f90df404b3b063,0xf82df7178b2843b4,0x5cf90df73b5c078b,0x7983df078b7e82df,0x7373df078b0708b3,0x107034fe82df0740,0x599b3df12a22a2df,0x1b1043df210b2570,0x57d0df191092df49,0xdf10194913b192df,0xf1eb4b12191506b2,0xc1cbeb154505c11d,0xd2df11c2df21fd10,0x20f1e0f1d2df10c2,0xdf1a92dfdb121025,0xdb111df1211df292,0xb2109b423df21252,0xf2128b20941af258,0x2df28b392df2f90d,0x62df28b292df2159,0xb3c63df22f0248b3,0x2f1508b02b22f207,0x2f2392df02100b22,0x57c3df952892df02,0xf33df210b25252fd,0x9168c3df16deb0c1,0x191592df8bec0df1,0xd9451992df9892df,0x7f9c3df1315cb956,0x95210c1311c5345f,0xf12156d9343ac3df,0xc10b25205f7fbc3d,0x0107070102b102b9,0x85c0f5d3df1a15b1,0x3b4175b2a3df5bb5,0x181010514eb3a2df,0x5020494eb1b02010,0x04a58504013f93df,0x0402402b02b02b07,0xb9f0402070ac07ac,138166283760]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[VT,Jo,Jd,Ja,Jb,Jc,Jf,Je],[VT,Jd,Ja,Jb,Jc,Jf,Je],[VT,Jd,Ja,Jb,Jc,Jf,Je,Jh],[XW,JJ,Ja,Jb,Jc,Jf,Je],[XW,Jd,Ja,Jb,Jc,Jf,Je],[JH,J8,Ja,Jb,Jc,Jf,Je],[JH,Jv,Ja,Jb,Jc,Jf,Je],[JH,Jv,Ja,Jb,Jc,Jf,Je,Jh],[JH,JJ,Ja,Jb,Jc,Jf,Je],[JH,Jd,Ja,Qw,Jb,Jc,Jf,Je],[JH,Jd,Ja,0xccceccceccceccce,Jb,Jc,Jf,Je],[JH,Jd,Ja,YK,Jb,Jc,Jf,Je],[JH,Jd,Ja,Jb,Jc,Jf,Je,J7],[JH,Jd,Ja,Jb,Jc,Jf,J7],[JH,Jd,Ja,Jb,Jc,VJ,Je],[JH,Jd,Ja,Jb,Jc,0xffff000affff000a,Je],[JH,Jd,Ja,Jb,Jc,Vd,Je],[JH,Jd,Ja,Kd,Jc,Jf,Je],[JO,JD,Jd,Ja,Jb,Jc,Je],[JO,JJ,Jd,Ja,Jb,Jc,Jf,Je],[JO,JJ,Ja,Jb,Jc,Jf,Je],[JO,Jd,Ja,Jb,Jc,Jf,Je,Km],[JO,Jd,Ja,Jr,Jc,Jf,Je],[0x0c0c0c0c0f0c0f0c,Jd,Ja,Jb,Jc,Jf,Je],[0x0c0c0c0cff0cff0c,Jd,Ja,Jb,Jc,Jf,Je],[XX,Jd,Ja,Jb,Jc,Jf,Je],[0x0cae0cae0cae0cae,Jd,Ja,Jb,Jc,Jf,Je],[0x0e0c0e0c0e0c0e0c,Jd,Ja,Jb,Jc,Jf,Je],[QN,Jo,Jd,Ja,Jb,Jc,Jf,Je],[QN,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jx,Jn,Jj,Ja,Jb,Jf,Je],[Jx,Jj,Jd,Ja,Jb,Jf,Je,Jh],[Jx,JD,Jd,Ja,Jb,Jc,Je],[Jx,JD,Jd,Ja,Jb,Je],[Jx,Jd,Ja,Jb,JL,Jf,Je,Jh],[Jx,Jd,Ja,Jb,KT,Je],[Qo,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Qo,Jd,Ja,Jq,Jc,Jf,Je],[X2,Jd,Ja,Jb,Jc,Jf,Je],[Qp,Jd,Ja,Jb,Jc,Jf,Je],[Qp,Jd,Ja,Jb,Jc,Jf,J7],[0x0f0f0f0f02020202,Jd,Ja,Jb,Jc,Jf,Je],[0x0f0f0f0f03000300,Jd,Ja,Jb,Jc,Jf,Je],[0x0f0f0f0f08080808,Jd,Ja,Jb,Jc,Jf,Je],[0x0f0f0f0f0a000a00,Jd,Ja,Jb,Jc,Jf,Je],[0x0f0f0f0f0c000c00,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jn,Jd,Ja,Jb,Jc,Jf,Je],[Jo,JT,Jd,Ja,Jb,Jc,Jf,Je],[Jo,V4,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jj,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jj,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jo,Jv,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jd,Ja,Q6,Jb,Jc,Jf,Je],[Jo,Jd,Ja,Jb,JL,Jc,Jf,Je],[Jo,Jd,Ja,Jb,Jc,Y9,Jf,Je],[Jo,Jd,Ja,Jb,Jc,JM,Jf,Je],[Jo,Jd,Ja,Jb,Jc,Jf,Je,Vi],[Jo,Jd,Ja,Jq,Jc,Jf,Je],[Jo,Jd,Ja,Jc,Jf,Je,Jw],[Jo,Jd,Ja,Jc,Jf,Jh,Jg],[X4,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Vq,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Vr,JA,Ja,Jb,Jc,Jf,Je],[Vr,Jd,Ja,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 765 [0x52c90f5232c5212f,0x2360522c90f53cd0,0x207ccd2725320cd0,0x010480df01083df0,0xba4ba4b05b01020a,0x0cd0102320a02b02,0x65232090952120cd,0x0a01061183df0a20,0x707212015f010424,0x723b053b242420a5,0xb7a757970b7970b0,0xa2b03a70707a7970,0x0e53df4702b02b03,0x016101a83df3b474,0x2c16d0df1ab412c1,0xdf1880df10f73df1,0x94eb541880df16d0,0x48ab4d2f43415c04,0x5ab8a2df4ec7d3df,0x0b15f454cd0df424,0xdf101f019101f0b4,0x04942414b614b9a2,0xfdb631dfdb251454,0xfdb631df04eb4d2d,0xfeb5da2dfeb0ea2d,0x4fd4db5631dfad1d,0x2f4bb4aab4fd0419,0xf05b40c0b2fe4f0b,0xb2dfa5f4b10a323d,0x040ff0df40fa2df0,0x050f480800bab4ad,0x1b2df7bd348050f4,0x12df0fd04240fd43,0x33b2df1bdaab49b3,0x49b412122c1429b4,0xb2df0ba040201461,0x0b71b0b920f00b27,0xb70b10b20f94f6bf,0xf0b70b920f113dfd,0x202b9a0b20f9cf7b,0x20601df0220f0210,0x2070920f0d2f0910,0xfab2df2712701027,0x20f21212db212767,0xdb2c05217b13d0df,0xdb90fdb2ccddb90f,0xb05db22c390df90f,0x4a2df3b5b83df3bd,0xa2df212c0db2c4db,0x21ad90f0482dfa0d,0xf3d2dffb2dfad20f,0x1ab2df2cd6fa8f90,0xad722c880df90f12,0x045db0222df90f2c,0x5b5f20c520f2109b,0x80df2cbb2dfcb2df,0xdf20c2df2cdb2df8,0x462df90f292dfeb2,0x2c572022f020db23,0xf2e0f21cb2dfcd21,0xd9f2db2df5260ffc,0x68f322df9c2df2cd,0x82df5051531df040,0xdf8bf811df25db05,0xdf0251db525db531,0x1df059b51fddb411,0xf5eb2df2cb2df551,0xdb411dffd1df511d,0x0c4d2df521411df2,0xdb3b5412df15e0f5,0x2c2df105aea2df51,0x51dbb51df1a11df2,0x51452dbe52df1e0f,0x51f52df2e0f512ab,0xe0f122cac2df252f,0x2df2520f0c382df2,0xb25622df20c2db52,0x1d9db6d56ddb60fd,0x92c50c2df2c22c29,0xf92c255c9c2df9bf,0x0b2120c19612722d,0xf21cb2a7d2df5219,0xb102030902d3df81,0x0053df81f08d0704,0xf010482081ffaf01,532233]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[VW,JD,Jd,Ja,Jb,Jc,Je],[0x2222222200220022,Jd,Ja,Jb,Jc,Jf,Je],[0x2222222220202020,Jd,Ja,Jb,Jc,Jf,Je],[Vs,JJ,Ja,Jb,Jc,Jf,Je],[Vs,Jd,Ja,Jb,Jc,Jf,Je],[Jn,Kg,Jj,Jb,Jc,Jf,Je],[Jn,QW,Ja,Jb,Jc,Jf,Je],[Jn,J1,Ja,Jb,Jc,Jf,Je],[Jn,Jj,Ja,Jb,Jr,Jc,Jf,Je],[Jn,Jj,Ja,Jb,Jq,Jc,Jf,Je],[Jn,Jj,Ja,Jb,Jc,Jf,Je,Jh],[Jn,Jj,Ja,Jb,Jc,Jf,Je,Jg],[Jn,Jj,Ja,Jb,Ji,Jf,Je],[Jn,Jj,Jy,Jb,Jc,Jf,Je],[Jn,J9,Ja,Jb,Jc,Jf,Je],[Jn,JA,Ja,Jb,Jc,Jf,Je],[Jn,Jv,Ja,Jb,Jc,Jf,Je],[Jn,JB,Ja,Jb,Jc,Jf,Je],[Jn,JB,Ja,Jb,Jc,Jf,Je,Jg],[Jn,JJ,Ja,Jb,Jc,Jf,Je],[Jn,Jd,Ja,Jb,KF,Jc,Jf,Je],[Jn,Jd,Ja,Jb,J2,Jc,Jf,Je],[Jn,Jd,Ja,Jb,KM,Jc,Jf,Je],[Jn,Jd,Ja,Jb,Kc,Jc,Jf,Je],[Jn,Jd,Ja,Jb,Jc,Ji,Jf,Je,Jh],[Jn,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[Jn,Jd,Ja,Jb,Jc,Vc,Je],[Jn,Jd,Ja,Jb,Jc,0xffff0022ffff0022,Je],[Jn,Jd,Ja,KM,Jc,Jf,Je],[Jn,Jd,Ja,Jc,Ji,Jf,Je,Jg],[QO,Jd,Ja,Jb,Jc,Jf,Je,Jg],[QP,Jd,Ja,Jb,J2,Jc,Jf,Je],[QP,Jd,Ja,Jb,Jc,Jf,Je],[KJ,Jj,Jd,Ja,Jb,Jc,Jf,Je],[KJ,Jd,Ja,Jb,Jr,Jc,Jf,Je],[KJ,Jd,Ja,Jb,Jc,Jf,Je],[JT,JD,Jd,Ja,Jb,Jc,Je],[JT,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[JT,Jd,Ja,Kc,Jc,Jf,Je,Jg],[0x330033003f003f00,Jd,Ja,Jb,Jc,Jf,Je,Jg],[QQ,Jd,Jb,Jc,Jf,Je,Jh],[0x3333333300220022,Jd,Ja,Jb,Jc,Jf,Je],[0x3333333302020202,Jd,Ja,Jb,Jc,Jf,Je],[0x3333333303000300,Jd,Ja,Jb,Jc,Jf,Je],[0x3333333322002200,Jd,Ja,Jb,Jc,Jf,Je],[JU,Jj,Jd,Ja,Jb,Jc,Jf,Je],[JU,Jd,YE,Ja,Jb,Jc,Jf,Je],[JU,Jd,Ja,Jb,Jc,0xff33ff33ff30ff30,Jf,Je],[JU,Jd,Ja,Jb,Jc,Jf,Je,QG],[JU,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[JU,Jd,Ja,Jc,Ji,Jf,Je,Jg],[JU,Jd,Jb,Jc,Jf,Je,Jw],[JU,Jd,Jb,Jc,Jf,Jh,Jg],[0x3333333333303330,Jd,Ja,Jb,Jc,Jf,Je,Jg],[0x33ff33ff30f030f0,Jd,Ja,Jb,Jc,Jf,Je],[Yd,JJ,Jd,Ja,Jb,Jc,Jf,Je],[Yd,JJ,Ja,Jb,Jc,Jf,Je],[Ye,JB,Jd,Ja,Jb,Jc,Jf,Je],[0x4444cc444444cc44,JD,Jd,Ja,Jb,Jc,Je],[VZ,JA,Jd,Ja,Jb,Jc,Jf,Je],[VZ,JA,Ja,Jb,Jc,Jf,Je],[Kg,Jj,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Kg,Jj,Jd,Ja,Jb,Ji,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 853 [0x042cb41b0b71b12f,0x08d0303c01df0201,0x013d1df0101383df,0x12e1df4b01d93df2,0xd10ed9d2df011f40,0xfb481f414a7102b0,0x12704bb0bb2af414,0x611b4274121493f4,0x2dfad2df201b4601,0x0ab2df21cd2df0dd,0x43060314c0ab4fc2,0x2df7bd2df3e6f010,0xed2df0b2f21210cd,0xfcb2f49c0fc107c1,0xd2df40b00b02bfc4,0x5fc5fbb7fb9d2dff,0xfb2f0dd2df1fc70d,0xd2df3af4bbfced2d,0xb1a021b022b12d0f,0x60b2f01b040b2f05,0x1b0e2df021b0102b,0x1df01b010c51df60,0x90905c4c1e2df0c5,0xc307c707b237f010,0x01b0401483df061f,0xdf7fb20383f05201,0x45b40b40a04303e1,0x01481f404204e1df,0x301024101410abf4,0x40120dd2df5b4104,0x2df7b021075e2df2,0xf79265c12761412e,0xdf0e2df7b19fcd2d,0x077b07275e2df1e2,0x040471b407021bab,0x099f307e1df4081f,0x9f5b14304554f00b,0xe2df5b77f0ed2df9,0xc99f099f822df035,0x7bbf079709730707,0xb0b152f503074b10,0xbdb0bdbcbf0b20bd,0x52f2ab52f20b52f0,0xf281f1ab22df2db2,0xf7e2df4212781f01,0xffb421fb24af4281,0xffb05fb0148fb562,0x12528a2dffb4fb81,0x81f8e2dfab3a2df5,0xfb27bc02dffb2fb2,0x21281f2781f8262f,0x0f403d53df4c22df,0x9274d3df3d0df205,0xa017b02121210121,0xa130b7b07b17b050,0x9b3d0df262143013,0x9c209c0b240429b2,0xb20201e93df2a2a0,0x2a32420202c83df3,0x1df213231c236f20,0x3232135c131c7383,0x2123ee2df1205c21,0xdf7b47b139c0df13,0x35c9c0df13213fe2,0xdf94c254c31535c1,0x534c172df93231f2,0xdf336f3380df336f,0x236f31c12f2df1f2,0x30c272df336f236f,0x531c92f2df363932,0xc1929315c372df93,0x0104c312a0b12955,0x0df03b08b0231c13,0x1f3b016e73df7b5c,0x8d1015c0df101ab1,0x683df04f16783df1,0x2104f1015c0df101,0x0320f70df71c0303,0xb75f2df1c702c074,0x7a15b123b314b1b4,0x401643df016c0df0,0x18d1016c0df10101,0x3dfc43df1bbf43df,0x1016c0df10169fe4,0x823df60a0326f2df,0x8b1af2df03723df1,0x2df4b004f03b5c01,0xdf1a18dab7f2df8f,0x3df1cc89c4a4a633,0x3b413b45b433df33,0xdf14b70df49d2df1,2133719538]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[Kg,Jj,Jd,Jb,Jc,Jf,Je,Jh],[Kg,Jd,Ja,Jb,Jr,Jc,Jf,Je],[Kg,Jd,Ja,Jb,Jc,Jf,Je,Km],[Yf,Jj,Jd,Ja,Jb,Jc,Jf,Je],[Yf,Jd,Ja,Jb,Jc,Jf,Je],[0x550055005f005f00,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JX,Jj,Jd,Ja,Jb,Jc,Jf,Je],[JX,Jj,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JX,Jd,Ja,Jb,Jc,Jf,Je],[JX,Jd,Ja,Jb,Jc,Jf,Je,Jh],[V1,Jj,Jd,Ja,Jb,Jc,Jf,Je],[V1,Jd,Ja,Jb,Jc,Jf,Je],[Yl,Jd,Ja,Jb,Jc,Jf,Je,Jg],[0x7770777077707770,Jd,Ja,Jb,Jc,Jf,Je],[0x7777777770707070,Jd,Ja,Jb,Jc,Jf,Je],[0x7777777777007700,Jd,Ja,Jb,Jc,Jf,Je],[0x8880888088808880,JA,Ja,Jb,Jc,Jf,Je],[0x8888008888880088,JD,Jd,Ja,Jb,Jc,Je],[0x8888888888008800,JJ,Ja,Jb,Jc,Jf,Je],[JS,JA,Ja,Jb,Jc,Jf,Je],[JS,JJ,Ja,Jb,Jc,Jf,Je],[JS,Jd,Ja,Jb,J2,Jc,Jf,Je],[JS,Jd,Ja,Jc,Ji,Jf,Je,Jg],[0x8888888888aa88aa,Jd,Ja,Jb,Jc,Jf,Je],[0x888888888a8a8a8a,Jd,Ja,Jb,Jc,Jf,Je],[0x88888888aa88aa88,Jd,Ja,Jb,Jc,Jf,Je],[0x88888888ff88ff88,Jd,Ja,Jb,Jc,Jf,Je],[0x888a888a888a888a,Jd,Ja,Jb,Jc,Jf,Je],[QW,Jd,Ja,Jb,Jc,Jf,Je,Jg],[0x8a888a888a888a88,Jd,Ja,Jb,Jc,Jf,Je],[V4,Jd,Ja,Jb,Jc,Jf,Je],[V4,Jd,Ja,Jb,Jc,Jf,Je,Jh],[0xa0a0a0a0a8a8a8a8,Jd,Ja,Jb,Jc,Jf,Je],[V5,Jd,Ja,Jb,J2,Jc,Jf,Je],[V5,Jd,Ja,Jb,Jc,Jf,Je],[Yo,Jd,Ja,Jb,Jc,Jf,Je,Jh],[V7,Jd,Ja,Jb,Kc,Jc,Jf,Je],[V7,Jd,Ja,Jb,Jc,Jf,Je],[QX,Jj,Ja,Jb,Jc,Jf,Je],[0xa8a0a8a0a8a0a8a0,Jd,Ja,Jb,Jc,Jf,Je],[J1,Jj,Ja,Jb,Jc,Jf,Je],[0xa8aaa8aaa8aaa8aa,Jd,Ja,Jb,Jc,Jf,Je],[QY,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jj,JD,Ja,Jb,Jc,Je],[Jj,Qt,Ja,Jb,Jc,Jf,Je],[Jj,Jv,Ja,Jb,Jc,Jf,Je],[Jj,Jv,Ja,Jb,Jc,Jf,Je,Jh],[Jj,JB,Ja,Jb,Jc,Jf,Je],[Jj,JB,Ja,Jb,Jc,Jf,Je,Jg],[Jj,Jd,JP,Ja,Jb,Jf,Je,Jg],[Jj,Jd,Ja,Jy,Jb,Jc,Jf,Je,Jg],[Jj,Jd,Ja,Jy,Jb,Ji,Jf,Je],[Jj,Jd,Ja,Jb,VE,Jc,Jf,Je],[Jj,Jd,Ja,Jb,QA,Jf,Je],[Jj,Jd,Ja,Jb,Xo,Jc,Jf,Je],[Jj,Jd,Ja,Jb,Jr,Jc,Jf,Je,Jh],[Jj,Jd,Ja,Jb,Kd,Jf,Je],[Jj,Jd,Ja,Jb,Jq,Jc,Jf,Je,Km],[Jj,Jd,Ja,Jb,Qd,Jc,Jf,Je],[Jj,Jd,Ja,Jb,JL,Jf,Je,Jh],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Ke],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Kf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 888 [0x8b1bf2df048b212f,0x04f408b02048b1b0,0xb8b8f2df9f2df4b0,0x8a1c0f1a5d3df1aa,0xf4175b13a3df51cc,0x2df47e2dffb17f0d,0xb5c018b3baf2dfbf,0xf404f2094cc03b03,0x7412843b03b01004,0xe0df210623df14ab,0x71ee0df47243b21f,0xb7b170191fe0df81,0xb07b6034f3101c30,0x408b03b402304307,0x403b4bcf8b3b8b3b,0xdf8b2408b53b004f,0xab8b4004f8b249a1,0x2df0a3df3b13b08b,0xdf8b8903df8b214a,0x2424ad2df8b1b603,0x8bfa2dfb03df3b24,0x03df21518b4d22df,0xdf28b49703df21ba,0x23b803df0b2dfc03,0xf28b24e22dfbb2df,0xb02b214b093b562d,0x51df3b031c3b03b4,0x6383031313233b04,0xf1031c03b0bd2df3,0x6214b10191036d3d,0x0216031c20132121,0x63df06e2df710101,0x2010a10101070760,0xdb00b10102010a10,0xdf5b1040bb93df02,0x22df15b05b3503e3,0x032121fc17c1013f,0x020b024024102402,0xa214b104b9201021,0xc083f02c022c0212,0xf0390df02c024022,0x3df0210707cdb290,0xdb0b405b502db439,0xf042f05b042f1020,0xb042404914b2013d,0x01f0201f1418db1d,0x01f0201f42010101,0xf40b2f4a081fdbf0,0xb02b0b2f2b01b0b2,0x251021810161a102,0xb8b0421b021501b0,0x2fb213df313df044,0x06ccb486ab4cb2df,0x3df450f8cb413df4,0xa0613dfcb850f651,0x3df02b0b4161b014,0x10f3f273df020a91,0xdfc13df02b024240,0x0160909050212b13,0xfba13df0d13df246,0x206392df20db2df2,0x3dfe90df773df0a0,0x0e90df01d33df087,0x0e90dff13dfe82df,0xdf090973df507b0a,0x3df5c6e90df01e33,0x23df018fe13df302,0x0df702030307cfb1,0xdf1074b833df708b,0x03b7b0b8f2c0f493,0x38bb33df4b0b1f03,0xff6f47ab223df242,0xb4eb0df43b8dfd2d,0x8cc8d4c0f4c33df3,0x12121223df3b43b0,0x7193f42193f4193f,0x3b47031dfa2533df,0xd3df1478e0df73b4,0xdf541031df1423b5,0x33df47db0df41db0,0xf8e3df40723df176,0x5b3b5407feb1bf2d,0xad733df40f80dfad,0x03b2fb58f02fb2df,0xb79e0df2b8a62f4a,0x3b20833df77b0df2,0x03b093f40249afeb,0x3baaf23b215ab23b,0x250242ab4743b240,0xf0408b0df404b940,0xf2a70df523df233d,0xd3dfadab49b0eb2d,0x49424541b4331df7,0x80df41403df503df,0x92df4ad40813df48,0x28b4941b08b154a0,0x1333df40404f408b,0xb2df723df10823df,101128]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[Jj,Jd,Ja,Jb,Jc,Jf,Je,Vg],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Jg,K7],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Jg,Jw],[Jj,Jd,Ja,Jb,Jc,Jf,Je,K7],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Jw],[Jj,Jd,Ja,Jb,Jc,Jf,Kf],[Jj,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[Jj,Jd,Ja,Jb,Ji,Jf,Je,Km],[Jj,Jd,Ja,Jb,Ji,Jf,Je,Jh],[Jj,Jd,Ja,Jr,Jc,Jf,Je,Jg],[Jj,Jd,Ja,Ji,Jf,Je,Jg],[Jj,Jd,Jy,Jb,Jc,Jf,Je,Jh],[V8,Jd,Ja,Jb,Jc,Jf,Je,Jh],[0xaa00aa00eecceecc,Jd,Ja,Jb,Jc,Jf,Je],[J8,Jd,Ja,Jb,Jc,Jf,Je,Jg],[J8,Ja,Jb,Jc,Jf,Je,Jg],[J9,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JA,Jd,Ja,JY,Jb,Jc,Jf,Je],[JA,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JA,Ja,JY,Jb,Jc,Jf,Je],[JA,Ja,Jb,Jc,Jf,Je,Zu],[JA,Ja,Jb,Jc,Jf,Je,Jh],[Xa,Ja,Jb,Jq,Jc,Jf,Je],[0xaaaa0000aaaa00aa,Jd,Ja,Jb,Jc,Je],[QZ,Jd,Ja,Jb,Jc,Je],[QZ,Jd,Ja,Jb,Jc,Je,Jg],[Qr,Jd,Ja,Jb,Jc,Je],[Qr,Jd,Ja,Jb,Jc,Je,Jh],[Yr,Jd,Ja,Jb,Jc,Je],[0xaaaa0022aaaa0022,Jd,Ja,Jb,Jc,Je],[0xaaaa0088aaaa0088,Jd,Ja,Jb,Jc,Je],[JD,Jd,JP,Ja,Jb,Jc,Je],[JD,Jd,Qv,Ja,Jb,Jc,Je],[JD,Jd,Ja,Qx,Jb,Jc,Je],[JD,Jd,Ja,YR,Jb,Jc,Je],[JD,Jd,Ja,Jb,K0,Jc,Je],[JD,Jd,Ja,Jb,VG,Jc,Je],[JD,Jd,Ja,Jb,Jq,Jc,Je],[JD,Jd,Ja,Jb,Jc,Je,Qg],[JD,Jd,Ja,Jb,Jc,Je,Zv],[JD,Jd,Ja,Jb,Jc,Je,Jh],[JD,Jd,Ja,Jb,Jc,Je,Jg],[JD,Jd,Ja,Jb,Ji,Je],[Ys,Jd,Ja,Jb,Jc,Jf,Je],[0xaaaaaaaa00220022,Jd,Ja,Jb,Jc,Jf,Je],[KL,Jd,Ja,Jb,Jc,Jf,Je],[KL,Jd,Ja,Jb,Jc,Jf,J7],[Qc,Jd,Ja,Jb,Jq,Jc,Jf,Je],[Qc,Jd,Ja,Jb,Jc,Jf,Jh],[Yt,Jd,Ja,Jb,Jc,Jf,Je],[Qs,Jd,Ja,Jb,Jc,Jf,Je],[Qs,Jd,Ja,Jb,Jc,Jf,Je,Ke],[Yu,Jd,Ja,Jb,Jc,Jf,Je],[Yv,Jd,Ja,Jb,Jc,Jf,Je],[Qt,Jd,Ja,Jb,Jc,Ji,Jf,Je],[Yw,Jd,Ja,Jb,Jc,Jf,Je],[Jv,Jd,Ja,Jb,Jc,Ji,Jf,Je],[Jv,Jd,Ja,Jb,Jc,Ji,Jf,Je,Jh],[Jv,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[Jv,Jd,Ja,Jb,Jc,Jf,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 1102 [0x3b4c8f23b93b412f,0x4a203b40b1f3b28b,0x5b0f80df3031c5ab,0x3531c5fb0604b5b0,0x2e13df93fe03df20,0x72df2a02c933df30,0xb3e5f093b7b01064,0xb13b4b0f80df3b05,0xaf2ad253b04b5b23,0xd03df23b2020f4f5,0xf2ad2420293f2131,0xf420242a2120200c,0xf4941b411f413a3d,0x433df713df41603d,0x92df49b2df923df7,0x2df9e3df2b33df14,0x8d3df733dfad4c8f,0x3df2213df53f6af6,0x1cd2df6390543080,0x3dfb13dfa13df612,0xdad313107f13df02,0xcf60c2dfada33df6,0x2df60592df523df1,0xf4b3b43ab572df66,0xffb2a0df5bd2f017,0x58cc3b03b40b2a0d,0xafe2f39f2dfc33df,0x3b03b8313df4f5f7,0xd2df5bb03dfc03df,0x3df5b2a0dfe2fadd,0x5b9b2b9b4c13dfd1,0xf9bada33df5bad01,0x62dfe2f033df133d,0xfaaf2df493df0187,0xdf4b05b305baf080,0x733dff82df4b0f80,0x3df0a04bfb04b5b4,0x6f8af80f37f2df22,0xced2df5b305b35b0,0x123df5b2a0df80fe,0x3df3a33df5b80f5d,0xa672df80f5da3f93,0x021a0df8e3df01b4,0x040b1f4062042caf,0x508b12b33dfc33df,0xcf0208b09021b021,0xf21f33df09b28b04,0x28264142407c1c2d,0x978b35c6074b1f41,0xce1df72c0dfa7970,0xfa77ca707a4f04cf,0x056f4cf3c1df2c0d,0xf2c0dfa4cfa4c707,0x037b67ba271b772d,0x07ca20401df01292,0x8d108d0bf023b40a,0x0fde1df0ca0df3b1,0x0e2fad1b0207c70c,0xdf303df02090201b,0xa0df9bad5b05b203,0x5bc3f069f29fe2ff,0x10407c9b0ad015b0,0x5c1dfca0df8d3b10,0xf153df943df10ecf,0xdbb843df3bc0f0b4,0x902df802dfca0df8,0x0b38f75fd43df3b0,0x1d43df0d2f08dc0f,0x3df262df0bb0d2f0,0xbad6f2df1153df94,0x066f69f16ffa0df5,0x03df103df0d43df5,0xfb43df9bad0b1010,0xdf962dffa0dfa43d,0x8126b253df121862,0x80878650f650f767,0xdf453df6abb01df6,0x6353df9639ac0b01,0xc9553df3939077b7,0x53df39ab76808781,0x653df96cf2df2687,0xc2df2369ab3eb026,0x350f78692df20ab5,0x3f0b853dfab63fbb,0xb7050f3250f780b6,0x2b3611f80b350f20,0x48b464740780350f,0xcb6163df0b76e2df,0x41bcb0b741b0b647,0xb783ac3bb3ed7cf3,0x4b343bb63f2b2df0,0xcb413df73d7463df,0xcb6cb3413f53df74,0x3031b0b7030b03dc,0x03953dfa53df0646,0x13df6df2dfef2df3,0xdf4363df0b040475,0xf53df23263df61b2,0x0b0466c2df7c2df7,0xf2dfb53df39340b0,0x263df300b0613dff,0xb3563df0b34f53df,0xf63f463df7ac0b00,0x750f63fbb50f7350,0xf63f50f63f3363df,0xf0b9f102050f563d,0x0620bb9f763df0b9,0x14a3df02b6020104,0x2f0b9863df02b0a0,0x0b70b15a3df0b2b3,0xb9f4963df0b2b92b,0x1b47b4345424207b,0x1d0df4642b5a2df4,0x2ab792df48c2df7b,0x07fe1df070df0df6,0x2b2c50cd2b0cd2b6,0xb9813df2b97b14cd,0x192df94232df9cd2,0xb10f1df4b10a4020,0x4b1016a3df0623a7,0x10df0df41021f1df,0x5b1015b913df0104,0x6017a3df02b60471,0xd5ba63df0702b480,0x2f222f01022f8fbc,0xbc13df05b05b410e,0x3df5bcd0cd222f45,0xdf10b0532df7c307,0xdf5b10b10b210313,0xdff63df22b520d13,0xfd63df90222f0632,0xb1213dfcd6507c22,0x9f70df27f2370df7,0xdf7b9292a13df526,0x332df9c2df2cdf63,0xfa62df960892df20,0xc1df60cd692b872d,0x3df6cd0e2df6393a,0x073dfcd7b27279b1,0x0972df6390432df6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[0xaaaaaaaa88aa88aa,Jd,Ja,Jb,Jc,Jf,Je],[JB,Jd,Ja,Kb,Jb,Jc,Jf,Je],[JB,Jd,Ja,Jb,Jc,JM,Jf,Je],[JB,Jd,Ja,Jb,Jc,Jf,Je,Jw],[JB,Jd,Ja,Jb,Jc,Jf,Je,QG],[JB,Jd,Ja,Jb,Jc,Jf,Jh],[JB,Jd,Ja,Jb,Jc,Jf,Jh,Jg],[JB,Jd,Ja,Jc,Ji,Jf,Je,Jg],[Yx,Jd,Ja,Jb,Jc,Jf,Je],[Yx,Jd,Ja,Jb,Jc,Jf,Je,Jg],[KY,Jd,Ja,Jb,Jc,Jf,Je,Jg],[KY,Ja,Jb,Jc,Jf,Je,Jg],[Yy,Jd,Ja,Jb,Jc,Jf,Je],[Yy,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JJ,Jd,Ja,Kt,Jb,Jc,Jf,Je],[JJ,Jd,Ja,Jb,K2,Jc,Jf,Je],[JJ,Jd,Ja,Jb,Jq,Jc,Jf,Je],[JJ,Ja,Kt,Jb,Jc,Jf,Je],[JJ,Ja,Jb,K2,Jc,Jf,Je],[JJ,Ja,Jb,Jq,Jc,Jf,Je],[Vz,Ja,Jb,Jc,Jf,Je,Jh],[Qu,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Qu,Ja,Jb,Jc,Jf,Je,Jg],[Jd,0xae0cae0cae0cae0c,Ja,Jb,Jc,Jf,Je],[Jd,0xc0c0c0c0ccc0ccc0,Ja,Jb,J2,Jc,Jf,Je],[Jd,Xd,Ja,Jb,Jr,Jc,Jf,Je],[Jd,YE,Ja,Jb,Jc,Jf,Je,Jg],[Jd,Q3,Ja,Jc,Ji,Jf,Je,Jg],[Jd,Q3,Jb,Jc,Jf,Je,Jw],[Jd,Q3,Jb,Jc,Jf,Jh,Jg],[Jd,Ja,0xcccccccccececece,Jb,Jc,Jf,Je],[Jd,Ja,VA,Jb,Jc,Jf,Je],[Jd,Ja,VA,Jb,Jc,Jf,Je,Jg],[Jd,Ja,0xcccccccceecceecc,Jb,Jc,Jf,Je],[Jd,Ja,0xccccccccfffcfffc,Jb,Jc,Jf,Je],[Jd,Ja,Q4,Jb,Jc,Jf,Je,Jg],[Jd,Ja,0xccffccffc0f0c0f0,Jb,Jc,Jf,Je],[Jd,Ja,0xccffccffccfcccfc,Jb,Jc,Jf,Je,Jg],[Jd,Ja,YK,Jb,Jc,Jf,Je],[Jd,Ja,KQ,Jb,Jc,Jf,Je,KN],[Jd,Ja,YO,Jb,Jc,Jf,Je,Jg],[Jd,Ja,0xeceeeceeeceeecee,Jb,Jc,Jf,Je],[Jd,Ja,Jy,Jb,Jr,Jc,Jf,Je],[Jd,Ja,Jy,Jb,Jc,Jf,Je,Km],[Jd,Ja,Jy,Jb,Jc,Jf,Je,Jg],[Jd,Ja,JY,Jb,Jc,Jf,Je],[Jd,Ja,0xeeeeeeeecceeccee,Jb,Jc,Jf,Je],[Jd,Ja,Kb,Jb,Jc,Jf,Je],[Jd,Ja,Kb,Jb,Jc,Jf,Je,Jg],[Jd,Ja,Kt,Jb,Jc,Jf,Je],[Jd,Ja,Q6,Jb,Jc,Jf,Je,Jh],[Jd,Ja,Jb,KF,Jc,Jf,Je],[Jd,Ja,Jb,KF,Jc,Jf,Je,Jh],[Jd,Ja,Jb,Xk,Jc,Jf,Je],[Jd,Ja,Jb,Xk,Jc,Jf,Je,Jh],[Jd,Ja,Jb,YS,Jc,Jf,Je],[Jd,Ja,Jb,J2,Jc,Jf,Jh],[Jd,Ja,Jb,0xf0f0f0f0fffcfffc,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 998 [0x270202864021212f,0xdf25c020302bf320,0x17b24010207c3673,0x0634f221df203202,0x747f27bf7f7b137b,0x473df2909e13df32,0x05b7b31c34f20323,0xc07b307b47b17b0b,0x5f2df673df7b7901,0xdf21b1bf6404061b,0x6f70df1e2df67f70,0xf70df607279f13df,0xf6992df7b0732df6,0xb134cae3df7bb62d,0xf37b393bf3370df7,0x369573df37b9023d,0x3df09a72df367b39,0xdf4bf080f34f3159,0xc55f5b123df03e80,0x034f3473df573df1,0x40408ccb9f43034f,0xb907b393931c7b4b,0x93603904bfb07b9f,0x390df2f1df790793,0x2d1df9077c107909,0xdf0df4c4909390df,0x190832df92cd73df,0x28060cd211b911f9,0xfb90293936030cd0,0x8f023b40307c7029,0xba0df3b4b8d108de,0x7b04b8d63b3f1df0,0x0a7bf8ffb480dfa0,0x7b39fbb0df480dfa,0x0262193f1212104b,0x10a7b193f18d0df1,0xbfd8fba0df8d3b10,0x3b1b1fba0df8d105,0x3df3b1ba2df583df,0xfa02dfba0df8d628,0x7b28db1f1b1fb02d,0xdf51057f480dfa0a,0xfa0519e2dffb1583,0xdf112df012df480d,0x0df10583df10af80,0x1df952a93f17b18d,0x83df29bac2df2140,0x7bc62df2f01df9b8,0x1df09a7b4b5b931c,0x07ca7b5b90969f5f,0x69f9d1dfa21dfa7b,0xe2df9169f9a5b909,0xb72df9a21dfa5baf,0x4642bc0f2b9b0df4,0xb12db4c0f2b04948,0x14170b10b5c93df0,0xe83df54fb0512fb0,0xdf5cfb14fbd83df4,0x5c3013130b5c1951,0x130b1a1313043010,0x34312131c1193df5,0xf360f393934f2df9,0x0323294531c9193d,0x15f2815f24231c12,0x21015f297b9055c4,0x2df215f36f291321,0x8142124189219093,0xb15f0b15f24b1f42,0xa2df137e3df214b0,0x31c1314b12923239,0x12a30b0123a2c231,0x3df04c0f28c0f242,0x03f51df031013218,0x03090379039d3df7,0x48d3b4b6124b74b1,0x81c0f458e3df423b,0x23b493df0508bb3b,0xb63b2048d03b7b08,0xf7b823b24b1f4063,0x2c0f9e3df202773d,0xdf2923237b67b123,0x17b0a32df2c0f8f0,0xdf2c0f18d23b87b2,0x2ca0df8d62c0f502,0x4124ca0df8dc0f28,0x3df24b82626aa2df,0x8262120c01df23d3,0x33dfb32df2c01df2,0x02c2623ae3df25ce,0x593df1c1237367b1,0x1f2a2c72df3237b3,0xca2df2120602df2b,0xdb1f1282ba0df8d6,0xf1811df5531df428,0xa92df5850c01531d,0xf2502c83f232cab4,0x0f01515091d3df83,0xdf52cc32df90f2c9,0x2c3295259522c173,0x052f20d62df290f5,0x52f252f2408cc202,0x902892f892f892f8,0x2df5850c52129525,0xfb442f5b182cc2b9,0x8793df5b82fb4251,0xf5b45b185b8f80df,0x45a2df5013dfdb08,0x5b5b63df49fea0df,0x08fab0b40b1db151,0xa0df20f51ea0df5b,0x92dfa93df5d32dfe,0x00ba2e62dfea0dfc]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[Jd,Ja,Jb,YU,Jc,Jf,Je,Jh],[Jd,Ja,Jb,YV,Jc,Jf,Je,Jh],[Jd,Ja,Jb,QB,Jc,Jf,Je,Jh],[Jd,Ja,Jb,KM,Jc,Jf,Je],[Jd,Ja,Jb,QC,Jc,Jf,Je,KN],[Jd,Ja,Jb,Kc,Jc,Jf,Je,Jh],[Jd,Ja,Jb,0xf3f3f3f3f300f300,Jc,Jf,Je],[Jd,Ja,Jb,0xf3f3f3f3f3f0f3f0,Jc,Jf,Je],[Jd,Ja,Jb,Xp,Jc,Jf,Je,Jh],[Jd,Ja,Jb,0xf5f5f5f5c4c4c4c4,Jc,Jf,Je,Jh],[Jd,Ja,Jb,YZ,Jc,Jf,Je],[Jd,Ja,Jb,0xf8faf8faf8faf8fa,Jc,Jf,Je],[Jd,Ja,Jb,Jr,Qd,Jc,Jf,Je],[Jd,Ja,Jb,Jr,Jc,Jf,Je,Km],[Jd,Ja,Jb,Jr,Jc,Jf,Je,Jh],[Jd,Ja,Jb,Jr,Jc,Jf,Je,K7],[Jd,Ja,Jb,0xfaf8faf8faf8faf8,Jc,Jf,Je],[Jd,Ja,Jb,0xfafafafaf0faf0fa,Jc,Jf,Je],[Jd,Ja,Jb,Y3,Jc,Jf,Je],[Jd,Ja,Jb,K2,Jc,Jf,Je],[Jd,Ja,Jb,K3,Jc,Jf,Je,Jh],[Jd,Ja,Jb,K3,Jc,Jf,Je,Jw],[Jd,Ja,Jb,K3,JM,Jf,Je],[Jd,Ja,Jb,K3,Xt,Jf,Je],[Jd,Ja,Jb,0xfc54fc54fc54fc54,Jc,Jf,Je],[Jd,Ja,Jb,Kd,Jc,Jf,Je,VL],[Jd,Ja,Jb,0xfcfcfcfc00fc00fc,Jc,Jf,Je],[Jd,Ja,Jb,0xfcfcfcfcfc00fc00,Jc,Jf,Je],[Jd,Ja,Jb,Jq,JL,Jc,Jf,Je],[Jd,Ja,Jb,Jq,Va,Jc,Jf,Je],[Jd,Ja,Jb,Jq,Jc,Jf,Je,Xw],[Jd,Ja,Jb,Jq,Jc,Jf,Je,0xffffffff00fc00fc],[Jd,Ja,Jb,Jq,Jc,Jf,Je,Km],[Jd,Ja,Jb,Jq,Jc,Jf,Je,Zy],[Jd,Ja,Jb,Jq,Jc,KT,Je],[Jd,Ja,Jb,Jq,Jc,Zm,Je],[Jd,Ja,Jb,0xfcfcfcfcfffcfffc,Jc,Jf,Je],[Jd,Ja,Jb,0xfcfefcfefcfefcfe,Jc,Jf,Je],[Jd,Ja,Jb,0xfdccfdccfdccfdcc,Jc,Jf,Je],[Jd,Ja,Jb,Y5,Jc,Jf,Je],[Jd,Ja,Jb,Qd,Jc,Jf,Je],[Jd,Ja,Jb,Q9,Jc,Je],[Jd,Ja,Jb,Q9,Jc,Je,Jg],[Jd,Ja,Jb,VH,Jc,Je],[Jd,Ja,Jb,VH,Jc,Je,Jh],[Jd,Ja,Jb,0xff00ff000c000c00,Jc,Jf,Je,Ke],[Jd,Ja,Jb,JL,Jc,Jf,Je,Jw],[Jd,Ja,Jb,JL,Jc,Jf,Jh,Jg],[Jd,Ja,Jb,JL,JM,Jf,Je],[Jd,Ja,Jb,JL,Ji,Jf,Je],[Jd,Ja,Jb,JL,Ji,Jf,Je,Jh],[Jd,Ja,Jb,JL,Jf,Je,Vi],[Jd,Ja,Jb,0xff00ff00dd00dd00,Jc,Jf,Je,Jh],[Jd,Ja,Jb,KS,Jc,Jf,Je,Jw],[Jd,Ja,Jb,KS,Jc,Jf,Jh],[Jd,Ja,Jb,KS,Jc,Jf,Jh,Jg],[Jd,Ja,Jb,KS,Jf,Je,QG],[Jd,Ja,Jb,Y6,Jc,Jf,Je,Jg],[Jd,Ja,Jb,Va,Jc,Jf,Je,Jh],[Jd,Ja,Jb,Va,Jc,Jf,Je,Jg],[Jd,Ja,Jb,Va,Jc,Jf,Je,Jw],[Jd,Ja,Jb,Jc,0xff33ff33f030f030,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 848 [0x149b42414913412f,0x1df1eb323df1504b,0xcb51491013b50542,0xeb423df1507e0df1,0xf13bc63df5690df1,0xf4c12d2dfeb1690d,0x01f1cb510121690d,0x81f82881f281f424,0xf08095950822d3df,0x12abc1f01054483d,0x2123195124d3df52,0x101531df101cc218,0x03192f101a01df4b,0x47a2df5020249434,0x01f71c50297523ab,0xf219106d3df101f1,0x3b13a3bc0f3b4b01,0x15abfb252e83df54,0xbb5aeb8d02dfeb25,0x40a4b0a0df3beb85,0x5b93b04bd2f05025,0x73df55bad55b8cc3,0x8d3df5015b2545b2,0x595251b523d2df5a,0x84a2df52fb21a3df,0xa3bd2f3b185e2fa5,0x2df3b17b55c53b5b,0x5be02dfeb950eb3f,0x21258ebbbeb5093b,0xb5b42a28262a026b,0x262120cd024b8464,0x515ba0a7be32df28,0xdf480dfa0512fb12,0x0127243a5bcb8212,0x174250b515740b09,0xb74b2a2df1253df2,0x0b7cc510120feb74,0x212120b2012124b7,0x12124021212db201,0x23217b10b1910b19,0x01917b1525292025,0x7a07b3df17250191,0x0bcd0df2109b3df1,0xf782b7821742614b,0x2542a28279789d3d,0x404f32df28262126,0xf7a0df10a82df810,0x30301b7a0df8aa3d,0x49097a0df0b82df9,0xf00f2df917a0df91,0x9198306960dc91f1,0x982df810202e92df,0x2df2129128291210,0x2128204262621bbc,0xb4fd1e3df54d92df,0x12df25f7f5249411,0x13df4b1024212516,0x07f1df95523df252,0xdfd2e3df5102170f,0x12df1565fdad3df6,0x424245fdab959457,0x3df9b0882df8fd49,0x0df829b8fd08cca4,0xac89b82d0df8fd2d,0xfeb05313df4b99b0,0x052d0df8f1dfb43d,0xdf5012d0df252545,0x29b99b4812df1ad3,0x95883df258ebcceb,0xf0a2df512df7d2df,0x0421b56524b01a2d,0x5235253ab4240106,0x1c51912df32bd3df,0xf6dec0df9a0df453,0x5353ab4141b4ec0d,0x12df36cd3df56d63,0x4ec0dfab3431c45a,0xf10f92df93a5d393,0x190356dd3df53192,0x1fd121b565214b19,0xf525105250ab4240,0x4c0356ed3df5fda2,0xdf25f7f52104b901,0xa4c3202421251c12,56853347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[Jd,Ja,Jb,Jc,Zb,Jf,Je],[Jd,Ja,Jb,Jc,Zb,Jf,Je,Jh],[Jd,Ja,Jb,Jc,0xff55ff55f050f050,Jf,Je],[Jd,Ja,Jb,Jc,0xffccffccf0c0f0c0,Jf,Je],[Jd,Ja,Jb,Jc,Ze,Jf,Je],[Jd,Ja,Jb,Jc,Ze,Jf,Je,Jg],[Jd,Ja,Jb,Jc,JM,Jf,Je,Xx],[Jd,Ja,Jb,Jc,JM,Jf,Jh,Jg],[Jd,Ja,Jb,Jc,0xfff0fff033303330,Jf,Je],[Jd,Ja,Jb,Jc,JF,Jf,Je],[Jd,Ja,Jb,Jc,JF,Jf,Je,Jh],[Jd,Ja,Jb,Jc,0xfff0fff0f3f0f3f0,Jf,Je],[Jd,Ja,Jb,Jc,Kv,Jf,Je],[Jd,Ja,Jb,Jc,Kv,Jf,Je,Jh],[Jd,Ja,Jb,Jc,Ji,Jf,Je,Xy],[Jd,Ja,Jb,Jc,Ji,Jf,Je,KG],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff02020202],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff03000300],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff0a000a00],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff22002200],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff33303330],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff77007700],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffff88aa88aa],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffffa0aaa0aa],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffffa8a8a8a8],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffffaa88aa88],[Jd,Ja,Jb,Jc,Jf,Je,Zu],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffffcceeccee],[Jd,Ja,Jb,Jc,Jf,Je,0xffffffffdd00dd00],[Jd,Ja,Jb,Jc,Jf,Je,Vg],[Jd,Ja,Jb,Jc,Jf,Je,0xfffffffff0faf0fa],[Jd,Ja,Jb,Jc,Jf,Je,Vh],[Jd,Ja,Jb,Jc,Jf,Je,0xfffffffff300f300],[Jd,Ja,Jb,Jc,Jf,Je,0xfffffffff3f0f3f0],[Jd,Ja,Jb,Jc,Jf,Je,0xfffffffff500f500],[Jd,Ja,Jb,Jc,Jf,Je,Zx],[Jd,Ja,Jb,Jc,Jf,Je,K7],[Jd,Ja,Jb,Jc,Jf,Je,Zy],[Jd,Ja,Jb,Jc,Jf,Je,VL],[Jd,Ja,Jb,Jc,Jf,Xw,Jh],[Jd,Ja,Jb,Jc,Jf,J7,Jg],[Jd,Ja,Jb,Jc,Jf,J7,Vh],[Jd,Ja,Jb,Jc,Jf,Vf,Jh],[Jd,Ja,Jb,Jc,Jf,KG,Jg],[Jd,Ja,Jb,Jc,Jf,K6,Jg],[Jd,Ja,Jb,Jc,VJ,Je,Jg],[Jd,Ja,Jb,Jc,Zi,Je,Jg],[Jd,Ja,Jb,Jc,0xffff0000ffff0f00,Je,Jg],[Jd,Ja,Jb,Jc,Vc,Je,Jh],[Jd,Ja,Jb,Jc,Zj,Je,Jh],[Jd,Ja,Jb,Jc,KT,Je,Jh],[Jd,Ja,Jb,Jc,KT,Je,Jg],[Jd,Ja,Jb,Jc,Vd,Je,Jg],[Jd,Ja,Jb,Jc,JI,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 682 [0x64b10b3df49b412f,0xdab4121b56524b84,0x438363a44b8363a5,0x2365235028cc32c2,0x24c2070652018329,0x12154543062df265,0x9bfd2e2dfa1f1212,0x05a1f0343df033df,0xa9f9f1dfda0dfa1f,0xda9fda0dfa9f9bfd,0xda0df9b0e3dfa9ff,0xfa1fa9fa1f8162df,0xfaf1dfeb2505133d,0xa9f9ba1fd63df5a9,0x9b21b52fd3df50b1,0x0121f62df5da0df1,0x2f101cc612443df1,0x2df810fd492f8cc9,0x2514fd08cc404068,0xca2f8a2f82de2df1,0x0233df5db4ba2f8c,0x4505a2fbf1dfeb25,0x3df501a2f25251b5,0xf21b524d2df5fd2e,0x7018ebcceb1fd1a2,0xe3df515b04047540,0x210910218d42df03,0x2f290d2f010710b0,0x602021621209028d,0x601df2a8060a4280,0x0a08060202a08060,0x124980605b090d2f,0x52b4b826265d2df4,0x2df21252a2860909,0x262126204442df6d,0xfebf9a4ca8464a48,0x69a0ba4c2909690d,0x1918616b73df0a89,0x098161612c73df10,0x601df28cc390989c,0xa95b182621202cf2,0x9d2f2919050d2f5b,0x989bb0df35b642df,0xf26f907860909070,0xdf920f514c2909a2,0xdf46498969190742,0x1df9a4c59b9457b2,0xa4c4373df863dfef,0xf9a4ca1b911f9a0b,0xa4c4a73df963df59,0x96212a1b911f9a0b,0xf693e3df601df4c6,0x907601df1b90942d,0x16d04c90a63df87f,0x94c890a42df920f9,0x619394e3df393916,0xdc639395e3df34c3,0x37a0df3f1f393913,0xcc2df216952ac639,0x1dc95261b120abdc,0xb61b1204dcdc2df2,0xdfdc3b2df9b61b61,0xc2df517b3df218b3,0x64b3df5b3df1b9bf,0x5d317b3df8b3df3a,0x3a0a4c386b3df3a3,0xcb3e2df8b1bac11f,0x8b0ba23df6a2df8b,0xc1dfeaf8b953df0b,0xdf0b1bcb8a3df1b1,0x3dfcb21f1b21fae2,0xbfb3df21f4b2dffc,0xdf78f21f0c0df0b8,3251]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[Jd,Ja,Jb,Jc,JI,Je,Jh],[Jd,Ja,Jb,Jc,J4,Je],[Jd,Ja,Jb,Jc,J4,Je,Jg],[Jd,Ja,Jb,Jc,QF,Je,Jh],[Jd,Ja,Jb,Jc,Xu,Je,Jg],[Jd,Ja,KM,Jc,Jf,Je],[Jd,Ja,QC,Jc,Ji,Jf,Je],[Jd,Ja,Kc,Jq,Jc,Jf,Je],[Jd,Ja,Kc,Jc,Jf,Je,Jg],[Jd,Ja,Jr,Jc,Jf,Je,Jg],[Jd,Ja,Kd,Jc,Jf,Je,Jg],[Jd,Ja,KS,Ji,Jf,Je,Jg],[Jd,Ja,Jc,Ji,Jf,Je,Jg,Jw],[Jd,Ja,Jc,Ji,Jf,Jh,Jg],[Jd,Q4,Jb,Jc,Jf,Je,Jh],[Jd,KQ,Jb,Jc,Jf,Je,Jh],[Jd,Jy,Jb,Jc,Jf,Je,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 651) (nx := stop_x_7) (decHints stop_P 370 [0xfdb5db8b28b1b12f,0x1df2a53df0b2b23d,0xdf2d3f21f2c1df0c,0xb251b8b72f58be63,0xb0b1b21f1b21f251,0x0bdb55b2df0d3dfd,0xb3df2cb5eb3df21f,0xf0c0df20d2df5cbb,0x9f20bca3df5b6f21,0x3f03df1bdb3df0bc,0x3df30bc23df4e2df,0xbf83dfd60dfdafb5,0x702df0c3dfbe2dfc,0xb851dfd60df5d0df,0xce2df5093df30b60,0x0b44f1c3df2c3df3,0xac03f30b3636e3df,0x65fc53dfdc9b3030,0x6b2df9b0b1b8b030,0x517c3df218c3dfdc,0xa31b21f1b9b1d2df,0x35d319c3dfac3df3,0x42401facd60dfaca,0xf48acf3d3df08282,0x73c0df85f4843c0d,0x2161203c0df052df,0x2f97f1b0df4b1021,0xd3df92f1202086f9,0xf0f9f92f17d21214,0x0df1010152df1b0d,0xdf5bec5b1d72df1b,0xdf5d83df873df973,0x8d3df5b80f0508e2,0xbf02df80fec34543,0x0a0252df80f00af5,0x3df07a8e72df80f5,0x02df5b0df782df83,0x7f4c4b07028fa2f2,0x5b0df0a2f1a2febe,0xdf5b0df1010452df,0xd3df35d35d318f72,0x5db12df35dbd3dfc,0xdf302dfeb5933df3,0x0df5350473df5bc0,0xf5652df3536f51bc,0xa2f525aed3dfbd3d,0x2dfeb0b082dfeba5,0x33df6d5e2df5b128,0xdff63dffbf990dfa,0xb5573df5b54f5073,0xdfeb193df10b16d5,0xf990df6d2f2df1f2,0xcd3dfad3df6d852d,0x0df6d60e3dffd3df,0xb10c182df072df99,0x1c624b57e3df4b64,0x20c80df0b1f288f3,0x000204952df9e3df]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 865 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[Ks,JH,Jd,Ja,Jb,Jc,Jf,Je],[Ks,Jd,Ja,Jb,Jc,Jf,Je],[Ks,Jd,Ja,Jb,Jc,Jf,Je,Jg],[KB,Jd,Ja,Jb,Jc,Jf,Je,Jg],[KU,Jd,Ja,Jb,Jc,Jf,Je],[KU,Jd,Ja,Jb,Jc,Jf,Je,Jg],[J3,Jn,Jd,Ja,Jb,Jc,Jf,Je],[J3,Jd,Ja,Jb,Jc,Jf,Je],[J3,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Qi,Jd,Ja,Jb,Jc,Jf,Je],[Qi,Jd,Ja,Jb,Jc,Jf,Je,Jh],[VM,Jd,Ja,Jb,Jc,Jf,Je],[Jt,Jk,Jd,Ja,Jb,Jc,Je],[Jt,JC,Jd,Ja,Jb,Jc,Jf,Je],[Jt,JO,Jd,Ja,Jb,Jc,Jf,Je],[Jt,Jx,Jd,Ja,Jb,Jc,Jf,Je],[Jt,JT,Jd,Ja,Jb,Jc,Jf,Je],[Jt,Jd,JP,Ja,Jb,Jc,Jf,Je],[Jt,Jd,Ja,Jb,Jq,Jc,Jf,Je],[Jt,Jd,Ja,Jb,Jc,JM,Jf,Je],[Jt,Jd,Ja,Jb,Jc,Ji,Jf,Je],[Jt,Jd,Ja,Jb,Jc,Jf,Jh],[Jt,Jd,Ja,Jb,Jc,Jf,Jg],[J5,Jl,Jd,Ja,Jb,Jc,Je],[J5,Jk,Jd,Ja,Jb,Jc,Je],[J5,JN,Jd,Ja,Jb,Jc,Jf,Je],[J5,JH,Jd,Ja,Jb,Jc,Jf,Je],[J5,Jx,Jd,Ja,Jb,Jc,Jf,Je],[J5,Jj,Jd,Ja,Jb,Jc,Jf,Je],[J5,Jd,Ja,Jb,Jc,Ji,Jf,Je],[K8,Jd,Ja,Jb,Jq,Jc,Jf,Je],[K8,Jd,Ja,Jb,Jc,Jf,Je],[JK,Jl,Jd,Ja,Jb,Jc,Je],[JK,Jk,Jd,Ja,Jb,Jc,Je],[JK,JH,Jd,Ja,Jb,Jc,Jf,Je],[JK,JO,Jd,Ja,Jb,Jc,Jf,Je],[JK,Jn,Jd,Ja,Jb,Jc,Jf,Je],[JK,JS,Jd,Ja,Jb,Jc,Jf,Je],[JK,Qc,Jd,Ja,Jb,Jc,Jf,Je],[JK,Jd,YJ,Ja,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 1040 [0x037e80df05b1c4df,0xc03030bb713df067,0x4df31b0603f44f09,0xa0a08061b340f002,0x0e1f69c6bc13f680,0x1f6e1f31f6a3f91f,0x4df3a3964c934c37,0x90503603f39c3d7a,0x618f9639372f1c93,0xa9ddd04dfc04df4c,0x0c4c68a4df574df9,0xf54f92c19cf70c4c,0x0dfc9f94c456f960,0xf91948cf92c66fd7,0xdfa04df86811b911,0x4a68bc841f81b124,0x1f61f800f08cc00f,0xdfb04df969800f8d,0x9a4df9341f94c224,0x90961f64f9037ba6,0x3f94361f905000f4,0x3074f961f00f5d02,0xdf05ba89cc82f9a8,0x63df07d53df06953,0xb083f02b83f60bb3,0x3f694f84f0743f02,0x83f40f0534dfd9f8,0xb6bc55f680a0a080,0x83f22b2022b22b62,0xdf269b3fc3f60a4f,0xdf074df29b20c634,0x952694f22be0faa4,0x5f20925f45f283f2,0x0f204df86876f263,0x0f868bc8a734df8b,0x28242408cc202023,0xc834df2b0f2830f8,0x4df26ba4df270f20,0x5f28f252f2952a4a,0x282cc86f29b82046,0x934df81b324df868,0x885f6842fc4f468a,0xb3f61b58f6dc8f3f,0x68f78f364d871f6a,0x88f604d095fb6f36,0x2b98f6a6f0c6f4d0,0x3f8b72b0be9f4d8b,0x4d38afbcf2b8b4da,0x02b9af8b2bf4ff2f,0xb2c2b04dd6f8b52b,0x12c4e1f2b60f38f2,0x1f02b4d2b23c1fab,0xe1f2b32baaf2c2bc,0x60a060802c95fc1f,0x04d2b020e1f104b0,0x08a6f0e1fc5f0e1f,0xccf24b0212675f06,0xf06083af024d22b3,0x3dcf2b4b04b72bd3,0x27af02b4d2b6c8f0,0x4f2640f26acf2e1f,0x24d202e1f2b2321c,0x04d91f21b6f26e5f,0x2af23520262d4f4d,0xf5b15b1af264df6f,0xb5b96f4d04de1fa4,0xb4de1f5b9a1df4db,0xf0e1f07f5bbb24d2,0x64dc6f34d53f5be1,0x31f62b41fe4fbb4d,0xb22b22b5af61b85f,0x5f07ffb0df622b22,0x6fd5fe5f2fb0df6c,0xa5f6b5f2b8f88f6e,0x7afe1f6af6a6ac3f,0x3e5f9363afd6ff6f,0x39398f653fe1f4af,0xb22df622df2ba8f6,0xb61b61b81b8c1b3d,0xf962df1bbb1b6162,0xa0f1b81ba1ba672d,0x6471b61b11feaf1b,0xb2ba0f17ff5f161b,0xdf49b16a2bae2df4,0x9c2b16461b11b1c1,0xf70c707a803df72b,0x765676ab141b2c1d,0xf140c1481a7a1890,0xd3df4817f161f461,0xcb3df4b3df4682b3,0xdf41b3c1df4f3f4a,0x404f41461b4610c1,0x3df1bb14f3f06f46,0x0c284df1a4a11bcf,0x612dafcaf06f15b1,0xbbaf11b15b1e01df,0x1f41b16f5f141f10,0x2acf157fdd121674,0x4fd70df7f3df2616,0xdf81a1a181d70df1,0x213d1df757fddad0,0xfd8fdd124bfad0df,0xdd2d1dfad0dfd70d,0xdc22df81b922df86,0x0dff8f4e8f6cc683,0xf8bb868685bf686b,0x72df81b072df862d,0xf44b04049bf8a6a7,0x6bad1dfa0f8a9d1d,0xdf0809c0806ba0f8,0x1df000f7213df703,0xf48467f000f6043e,0xd4a400f41b48123d,0x60f454a4bbf60f4d,0x3dfa43df4802b080,0x80e8f46404a407e5,0xd93df41b082a3df0,0x0410fcbf0aabf401,0x4b04a40b00b4682b,0x40b40b80b8b0f404,0x1df0b432f6b4a19f,46]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[JK,Jd,Ja,Qw,Jb,Jc,Jf,Je],[JK,Jd,Ja,Jb,J2,Jc,Jf,Je],[JK,Jd,Ja,Jb,Jq,Jc,Jf,Je],[JK,Jd,Ja,Jb,Jc,Jf,Jh],[Vk,Jd,Ja,Jb,Jc,Jf,Je],[K9,Jd,Ja,Jb,Jc,Jf,Je],[Jp,Jj,Jd,Ja,Jb,Jc,Je],[Jp,Jd,Ja,Jb,Jc,Je],[Jl,JC,Jd,Ja,Jb,Jc,Je],[Jl,JO,Jd,Ja,Jb,Jc,Je],[Jl,Jx,Jd,Ja,Jb,Jc,Je],[Jl,Jn,Ja,Jb,Jc,Je],[Jl,JT,Jd,Ja,Jb,Jc,Je],[Jl,Jd,JP,Ja,Jb,Jc,Je],[Jl,Jd,Ja,Jb,Jq,Jc,Je],[Jl,Jd,Ja,Jb,Jc,JM,Je],[Jl,Jd,Ja,Jb,Jc,Ji,Je],[Jl,Jd,Ja,Jb,Jc,Je,Jh],[Jl,Jd,Ja,Jb,Jc,Je,Jg],[Jl,Jd,Ja,Jb,Jc,Je,KN],[Jk,JH,Jd,Ja,Jb,Jc,Je],[Jk,JO,Jd,Ja,Jb,Jc,Je],[Jk,Jx,Jd,Ja,Jb,Jc,Je],[Jk,Jx,Jd,Ja,Jb,Je],[Jk,Jn,Jd,Ja,Jb,Jc,Je],[Jk,JT,Jd,Ja,Jb,Jc,Je],[Jk,JS,Jd,Ja,Jb,Jc,Je],[Jk,Jj,Jd,Ja,Jb,Jc,Je],[Jk,JD,Jd,Ja,Jb,Jc,Je],[Jk,Jd,JP,Ja,Jb,Jc,Je],[Jk,Jd,Qv,Ja,Jb,Jc,Je],[Jk,Jd,Ja,Qx,Jb,Jc,Je],[Jk,Jd,Ja,Jb,K0,Jc,Je],[Jk,Jd,Ja,Jb,Jq,Jc,Je],[Jk,Jd,Ja,Jb,Jc,Je,Qg],[Jk,Jd,Ja,Jb,Jc,Je,Jh],[Jk,Jd,Ja,Jb,Jc,Je,Jg],[Jk,Jd,Ja,Jb,Ji,Je],[Kp,Jd,Ja,Jb,Jc,Je],[Ql,Jd,Ja,Jb,Jc,Je],[JG,Jd,Ja,Jb,Jc,Je],[JG,Jd,Ja,Jb,Jc,Je,Jh],[JE,Jd,Ja,Jb,Jc,Je],[JE,Jd,Ja,Jb,Jc,Je,Jg],[Vm,Jd,Ja,Jb,Jc,Je],[0x000a000a000a000a,JH,Jd,Ja,Jb,Jc,Jf,Je],[XI,Jn,Jd,Ja,Jb,Jc,Jf,Je],[JN,JO,Jd,Ja,Jb,Jc,Jf,Je],[JN,Jx,Jd,Ja,Jb,Jf,Je],[JN,Jd,JP,Ja,Jb,Jf,Je],[JN,Jd,Ja,Jb,Jq,Jc,Jf,Je],[JN,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JN,Jd,Ja,Jb,Jc,Jf,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 1650 [0x40b15f1b4841c4df,0xfa0b40badbf0b40b,0x80b80b80b5b80bb0,0xf080b60b000f40ba,0xf4e1dffd1df0b400,0x15f3df42c4f50b00,0x64df20b281400f12,0xfdd654df10b18200,0xf40240100f2a9d0d,0xdd1a400f2f8f9d0d,0x0dfaba400f47e1df,0x129d1df9d0dfdd9d,0xdbf41b6f3df85f42,0x4df4e1df41b2e1df,0x8a0df10f08fd1fa3,0x8f64643c6b99b1b4,0x09f5bf8a0df67f40,0xb9b46408f7e1df49,0x0df8bf908f8a0dfa,0x9b49b77f4ad1df8a,0x6d4f26bf8a0df7bf,0x0f82b0f2f3df0b62,0xf6ba33f4b34df2ab,0x1dfde1df4a2a121d,0xb0f424242ce1df12,0x96bb0f121df6b29f,0xb1b91f3df0b5b96f,0x0f1b0bb4f9424df0,0x5b1f1dfa590df6b0,0xf590df6b00f0f1df,0x590df6b00f5bfe1d,0x8696b00f2f1df41f,0xdf86c8bb83b3df6c,0xf1df8acebf81bbf1,0xf86cd0f5f1df6c6e,0xdf8d0f7f1df46c3c,0xaf1df868f1df43f1,0xbbc6cbc09f1dfd0f,0x8ac26f1b49f6cbcb,0x897f8c8659f1b88c,0xf2f688c687fac39f,0xdf2bf2f1bf2fbc1b,0x32df8c3dd22df422,0x2df11b82b6b32df3,0x2bc1f1bc1f8c8bd0,0x1b81b8c1b0d322df,0x4a7f1b3d2b6432df,0xdf8bd39fccbd2c41,0xbd6532df88c1ba22,0xa7f80112df1012df,0x2df2ba60df49f6c0,0xf2b6c02df612dff0,0xdf1ba60df812df43,0xdf6b12df712df912,0x2df012dfa12dfa60,0xdccede8fd12df6c1,0x32df83de22df88ce,0x1281b81712dfed66,0x2b7cfcc7cf0f12df,0x2df83df22dfe12df,0x0822df11b8c1b673,0xd1ba7f812df26f0d,0x8c18c181a7f1b213,0x1264bfa32df26181,0xdf2dbc8c88c2df8f,0xf8c3d1288c1b1912,0xdf8c68c21cf1212d,0xbbc8c897f8cbbce1,0x1bb522df8ca12dfb,0xb232df1022df8c1b,0x68cd32dfa7f8a7f5,0x702df59f6fe1df8c,0x1b21b21bb12df6bc,0x232dfc7f61b621b2,0xf2c7fc32df6112df,0x312df412df3da32d,0x2df828c280cf5bf6,0xc902df87f61b8ce0,0xf822dfa7fc12df6b,0x2df6f12dfd02df1c,0xfa32df832df1b3c3,0xd32dfa7f122df354,0xc3864f8c932df836,0x12df6bc8c68c63d8,0x8c1b0616722df8cd,0x512df8c3d06222df,0xf08642df0ac88c5b,0xf71b0a0bb76c442d,0x0a8061b342df372d,0x6ca7671f982df068,0x3df1b09d672cf0a7,0x9d162df1b61b3db1,0xf476a82df1b81a1b,0x49d1ba1b95fc1f24,0x1babd923df824f41,0x9d08a89d468a6a8a,0x6b3d46fc42df18a8,0x83d490dfa8a46f9d,0x8a23df942dfbd39f,0x42df9da42dfb42df,0xa8abd846fd42df8f,0xfbd842dfa8a86ba8,0x9da6fbd46f9d742d,0x01b9d17fe42df46f,0x6c1b252df08952df,0x2df7a061b0bb749f,0x0680fc80a342df97,0x2df6c1b6b3fb82df,0x52dffc0452df4735,0xf80552df7742df46,0xf86b062df0edd63d,0x04046c82df8aa72d,0x6b0b52df16b1b14b,0xbb76c1b4bc52df18,0xba1bab72df1b6c1b,0x1b6c1b6d82df1b81,0xe52df842dff52df1,0xdf8a83b3df6c86c0,0x2df8ac72df81b472,0xdf86ca352df6c6e8,0x46b8a362df46c1c0,0x0562dfa86b6462df,0x6e3df7e3dfbc6bc6,0xe3dfbcbb63f9e3df,0xb252df572df41b6c,0xca442dfd72df3ac1,0x6c87658ff82df066,0xf762dfcb6662df47,0xf865e3df80b3942d,0xe72df1b06b87a52d,0x86b1ba1b6092df8a,0x1f6e3df1b0d62df1,0xf1b6c1b61b21f1b1,0xf2f0b47852df752d,0xdfa1ba082df1b68f,0xf992df192df1be51,0x2dff62df11b81ba0,0x7e3df1b0be62dfa4,0x0b47252df1b61b2d,0xa482df1b81b78f2d,0x6492df1b61b5a0df,0x172dfb42df272df1,0x6ac73bb9e3dfac0b,0x82dfac318442dfac,0x89ddc872df1ac1b4,0xacbbd92df9df42df,0x812f26f70b6692df,0x13df72df78482df1,0x76262df714f182df,0x14f71362df6342df,0x282df1a1b9db6f0d,0xf14f81a819d1b14f,0xf2d1df1792df382d,0xfce3dfbc9d1df114,0xdc6dc03030dce60d,0xc80b03182df1b58f,0x92dfcbdc1b492dfd,0x2df892dfdcd42dfb,0x659f1b6a0f8dca69,0x72df1bee3df662df,0x2dfdc1ba0fe0f1d8,0x1b492df292dfbc14,0xf0b4df682df782df,0x2cf61d452df6fa4d,0xdf88fa0f69b462df,0xbb3f25f6a62dfb62,0x52df9b1b1d282df1,0xc92df9b1d61ba0fb,0x2dfa0fe42dfc42df,0xdf792df392df1da9,0xad1dfa0f052df152,0x1b9b865f9b8582df,0xdf172dffe3df87f3,0xfa0f3d9dd92dfe62,0x2df3242dfbc3892d,0xdf2b4df882df3869,0x2df552dfe52df1b4,0xc62df398fa0f3a56,0xdfad62df9d671f36,0xdf1b3a92dfa0fc52,0x52df38cf792df592,0x3a0f9de92df5d9dd,0xfbb97fac5d874fa8,0x272dfac0f3df762d,0x2fb92dfac3df62df,0xb9d652dfbbf52df0,0x02f6b9dc6fbb02f6,0xdf9d6b9df5fc92df,0xbbc63e3dfbc6be92,0xf92df2da0a2df2d1,0x1a2df1b1af2ddc6b,0x2dfadc2a2df1b6ba,0xbc62e3dfbc6bdc3a,0xbdc6b9d4a2dfbb1b,0xc5a2df1b6b9de4fb,0x64df0e3dfbc6b9dd,0xa2df6ac3b2df61b7,0xc6b2df1baa2df68e,0xacd80df88b2df1ba,0x02df2d80df89b2df,0xdf1b21b21b1e3df7,0x50df864df21b2142,0x2df273f6261b61b6,0x80dfba2df4b2dffa,0x676f965b2df2a5fd,0x80df21b21b21b21b,0xb2dfab2df73f61bd,0xf273fdb2dfd80df0,0x1b2df2b2dfacbb2d,0xf287b2df6bfd80df,0xbca2dfda2df8cb2d,0x61b564dfed3dfbc1,0xb2df68460df2c2df,0xdf8ac2df1b460dfe,0x0df460dfec2df190,0x939fd3df902df319,0x3d664df939242df3,0x7c2df3c2df36c2df,0xdf3a8f190dffb2df,0xdf460df618f968c2,0x2df0c2dfbc2df9c2,0x91b3fc2df190df4c,0x0df5c2df31bcc2df,0xf983190df0d2df46,0xfbc3d1c2df38dc2d,0x6d2df61bbc6bdd3d,0xd2df1b66b5d2df6a,0xca80a0f6ba0f6ba7,0x13df0bd07313df0e,0x809c09c09c09c068,0x63df4047ed753df0,0x0c02df402b404264,0xf1ba41ba323df2ba,0x2df1a2b0d4142cc1,0xc23dfaca89c1403e,0xa0bd2df1bda2b06a,0x0e2df2b6b2b6b8bd,0xdf16b1ec10ed2df1,0xe54df454df16b164,0x10d10ddda54df13d,0xb104e2df16bfd2df,0x9b3c9beb4df29b69,0x4ca4df69b0cc34df,0x9b594df99b1a4df6,0xb169b6a74dfb74df,0xdf6bd2df9b6169b2,0xd2df514e2df215e2,0xdf61e2df2e2df9bc,0x24dfa6a1aa2dfba2,0x94df9ada4df6a4c5,0xd2dfa6a6c74df3a8,0x314e2df515e2df6e,0xb2df6a5ba5ddd2df,32189951]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[JC,JH,Jd,Ja,Jb,Jc,Jf,Je],[JC,Jj,Jd,Ja,Jb,Jf,Je],[JC,Jd,Ja,Jb,Jc,Jf,Je,Jg],[QL,Jd,Ja,Jb,Jq,Jc,Jf,Je],[JQ,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Qn,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Qa,JH,Jd,Ja,Jb,Jc,Jf,Je],[Qa,Jn,Jd,Ja,Jb,Jc,Jf,Je],[Qa,Jd,Ja,Jb,Jq,Jc,Jf,Je],[Qa,Jd,Ja,Jb,Jc,Jf,Je],[VR,Jd,Ja,Jb,Jq,Jc,Jf,Je],[VR,Jd,Ja,Jb,Jc,Jf,Je],[0x0808080808080808,JH,Jd,Ja,Jb,Jc,Jf,Je],[VS,JH,Jd,Ja,Jb,Jc,Jf,Je],[VS,Jd,Ja,Jb,Jc,Jf,Je],[JH,JT,Jd,Ja,Jb,Jc,Jf,Je],[JH,Jd,JP,Ja,Jb,Jc,Jf,Je],[JH,Jd,Ja,Jb,Jc,JM,Jf,Je],[JH,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JH,Jd,Ja,Jb,Jc,Jf,Je,KN],[JO,Jj,Jd,Ja,Jb,Jc,Jf,Je],[JO,Jd,Ja,Jb,Jc,Jf,Je,KN],[Jx,Jn,Jd,Ja,Jb,Jc,Jf,Je],[Jx,JS,Jd,Ja,Jb,Jc,Jf,Je],[Jx,Jj,Jd,Ja,Jb,Jf,Je],[Jx,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Qo,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jd,Ja,Jb,Jc,Jf,Je],[Jo,Jd,Ja,Jb,Jc,Jf,Je,Jh],[X3,Jd,Ja,Jb,Jc,Jf,Je],[Vq,Jn,Jd,Ja,Jb,Jc,Jf,Je],[Vq,Jd,Ja,Jb,Jc,Jf,Je],[Jn,JT,Jd,Ja,Jb,Jc,Jf,Je],[Jn,Jj,Ja,Jb,Jc,Jf,Je],[Jn,Jd,Ja,Jb,Jq,Jc,Jf,Je],[Jn,Jd,Ja,Jb,Jc,JM,Jf,Je],[Jn,Jd,Ja,Jb,Jc,Ji,Jf,Je],[Jn,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jn,Jd,Ja,Jb,Jc,Jf,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 1116 [0x6403df7a9ca1c4df,0x913dff2fae03df2b,0xb7a76613df513dfa,0x2f2d6b0a2b0a3f70,0xe2df42badb3df2bf,0xce2df43f1dff2fab,0xf72bf90df2ba2b8b,0xf4d3df4c6a8bde2d,0xaea4df9f0dfa5d3d,0xa994df9a2a4df32f,0xdfde2dfa4c974df3,0x5cd6f32fd02df9f0,0xca4c4a3f5c4ee2df,0x0c2df9f0dfa32fa4,0x4df13df54df1871b,0x2dffe2df16b7ddb5,0x22d3df9b69b10b0f,0xdf9b0ce34df9b1b1,0xb32f3c9b3b4df0c0,0xf9b1518b28b170f9,0x2fe02df0c0df4f2d,0x35f58b5f2df2b5f3,0xdf9b0b132f29b18b,0x7f2df32f0c0df2f2,0x9b3f2df516f2df21,0xf0c0df86f29b7bf9,0x724df31ca2dfda2d,0xb4df851dfa635d4c,0x8f2df9f2df3a3834,0x51df82f9a31c5d31,0x2b3d7f02b1c2df38,0x9c053df0a09c09c0,0xff02df0202b9c02b,0xf2df27122b9c1051,0xbf2df0d5727270db,0x600d80a0a0802b9c,0x27270d640fa84df0,0xdf1a20342df0d51f,0x12fe2df18127a7b4,0x4df87d8a1b3df868,0xb87d2108cc7d26b8,0x2b9c00d2b51f00d2,0x0bb07413df0a09c0,0xf8a09c0809c09c4a,0x6c84df8bb81b824d,0x8ec0203df4ecbda4,0x2b218003df09c080,0xc080707ded07d2d0,0xa13df702bcf2df09,0x03dfa0a2b210700c,0x1f084df022d9c435,0xdf2da6a20a72d129,0x32b0c2de1dfa0f92,0x203df023c3fb4df2,0xf44f6444df09b09b,0xc23a03dfb03df031,0xd6544df9c540f209,0x6057f03df013df61,0x50a2067f2cf60c67,0xdf07ea2dffa2df6a,0x09c0ad03df061924,0xbb0a0a0a6113dfa6,0x2b914df42b5d2df0,0xb42becea3df4c1f8,0xf13dfec404c3df46,0x142ce13df41b4c1f,0x1614ec2ba4880df4,0xf244df1a1b160f10,0x3dfc13df12c1521d,0x41b13d12c12b14d1,0x51f4b0bb4a080a08,0xdf07012df723df40,0x010bb4a080a08742,0x6b2b868ec842df14,0xa723dfbd39f8a8a0,0x23df4ecbdff0dfbd,0xdf0202203df0ec08,0x0c9b1b120211bba3,0x5d1f61f461f280df,0xdfa5820a21623df8,0x23df00c4b04b0d34,0x112df280dfbd2df8,0x1f1014b040c5f61f,0x42df280df0c9b1d6,0x23df85461fe42dfc,0xf280df2f2dfa501b,0x1ba6503dfa180b2d,0x3facd0df321dfa8a,0x0df212df321dfa43,0x3df1e23dfa2af4cd,0x3df321dfacd0dfd2,0xdf933df2ca03df90,0x3df343df0c60f6a3,0xdfad2dfaf33df852,0xf2c20f60fe0f8d33,0x2df2ca33df0c733d,0xe6f60f312dfe0fcd,0xf043df20f243df0c,0xf60f0c60fe0f833d,0xb03df560f052dfe0,0xf521d60f7a3dfdb2,0x434dfdb9b59b623d,0x22c20f0c20f0ce0f,0xfe0f2c5b33df0c2c,0xc33df2d5f60f412d,0x20f0c2db2c45f52c,0x3df90c2c20f60f25,0xfe0f0c343df20c44,0xe33df58bf60f152d,0xe0f3f2df28f143df,0xdfa20f1b2df2b2df,0x1dfef2dfa1ba6d03,0x01dfa4b04b061f80,0xa61fa61f10512df8,0xf53df02df43df0a0,0x822b042751f563df,0xf82d8ed80612df40,0x84df80c5b4dff34d,0x81f822b82424ed6d,0x0412bfced80643df,0x3dff43df260826b4,0x6b2b0712df409c06,0x2b0b2f04b2f62bfc,0x653df42b60642bfc,0xb2f153df01be43df,0x53df4049f5f1df6c,0x0353df42b42bb2f2,0xf6c723df0553dffc,0x0352df6c0453dfb2,0x3df22b120d51f2b2,0xc2812df253df7605,0x422d82bfc124272f,0xc242912df46753df,0xf51f49c10a2df26f,0xc4843dffc0fc6b4d,0xa4f884df05bbb2bf,0xffc0553dffcbb10b,0xc451fa12dfbb853d,0x1f051f5b163df12f,0xfc652df7fc663df5,0x1dffc04a2dfbbfc6,0x2b20c22b261bbb0f,0xdf353df262b62b9b,0x163df726953dfb12,0xdf733df27263df60,0xc3b2df26fc204452,0x5ca0a643df051f64,0xdf30c3f84f6a24df,0x2b3740f902b97b43,0x3dfc12df453df64c,0x63df60727a53dfb5,0xdf6663df51f27272,0x2df6fc30fc7b0552,1925373756]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[Jn,Jd,Ja,Jb,Jc,Jf,Je,KN],[QO,Jd,Ja,Jb,Jc,Jf,Je],[JT,QW,Jd,Ja,Jb,Jc,Jf,Je],[JT,Jd,Ja,Jb,Kc,Jc,Jf,Je],[JT,Jd,Ja,Jb,Jq,Jc,Jf,Je],[JT,Jd,Ja,Jb,Jc,Jf,Je,Vf],[JT,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JT,Jd,Ja,Jb,Jc,Jf,Je,Jg],[QQ,Jd,Ja,Jb,Jc,Jf,Je],[JU,Jd,Ja,Jb,Jc,Jf,Je],[JU,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Yb,Jd,Ja,Jb,Jc,Jf,Je],[Kg,Jj,Jd,Ja,Jb,Jc,Jf,Je],[Yl,Jd,Ja,Jb,Jc,Jf,Je],[JS,Jd,Ja,Jb,Jc,Ji,Jf,Je],[JS,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JS,Jd,Ja,Jb,Jc,Jf,Je,KN],[QW,Jd,Ja,Jb,Jc,Jf,Je],[Yo,Jd,Ja,Jb,Jc,Jf,Je],[QX,Jd,Ja,Jb,Jc,Jf,Je],[J1,Jd,Ja,Jb,Jq,Jc,Jf,Je],[J1,Jd,Ja,Jb,Jc,Jf,Je],[Jj,Jd,JP,Ja,Jb,Jf,Je],[Jj,Jd,Ja,Jy,Jb,Jc,Jf,Je],[Jj,Jd,Ja,Jb,Jr,Jc,Jf,Je],[Jj,Jd,Ja,Jb,Jq,Jc,Jf,Je],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Km],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jj,Jd,Ja,Jb,Jc,Jf,Je,Jg],[Jj,Jd,Ja,Jb,Ji,Jf,Je],[J8,Jd,Ja,Jb,Jc,Jf,Je],[J8,Ja,Jb,Jc,Jf,Je],[J9,Jd,Ja,Jb,Jc,Jf,Je],[JA,Jd,Ja,Jb,Jc,Jf,Je],[JA,Ja,Jb,Jc,Jf,Je],[JD,Jd,Ja,Jb,Jc,Je],[Qc,Jd,Ja,Jb,Jc,Jf,Je],[Qt,Jd,Ja,Jb,Jc,Jf,Je],[Jv,Jd,Ja,Jb,Jc,Jf,Je],[Jv,Jd,Ja,Jb,Jc,Jf,Je,Jh],[JB,Jd,Ja,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 1277 [0xf01044df0611c4df,0x12df0102b0fcd43d,0xb0fc0fc016c53dfd,0xf2df2ba2b6d2df0b,0x7cf8d3f2b607cf8c,0x63df70fc02be12df,0x1ed860a52df7cf07,0x8a8101f824014b2b,0xdf101cc2107d2181,0x7b4df7d2fcf10f63,0x810126b28121b7da,0x21b0c144df21030f,0xdf230f9b30f4a4df,0xe63df30f129b23d0,0x8204b52df833df21,0x643df282cc26b212,0x3df7d5d4a3df0303,0x0f2b0df4c8b4dff6,0x31890b94df918303,0xdf2b0df07d2624df,0xc7d20203af30ff12,0x3df30f2b0dfa4ca4,0xdf30f7d5d02121e6,0xb0df1010c52df2b0,0x26843df2184c2df2,0x1df6b7d6b3a3df16,0xd26b4fe84df26272,0x7d2022df721df6b7,0x26b7dbaf173df26b,0xdf0a3df2626b43df,0x73df82380df0cc73,0xf4c0df8773dfa2a8,0xdd2df673df32560d,0xf560df122df4c0df,0x0df24c24c380df4a,0x52df4c0df380df56,0xc14df3a393560dfd,0x37b4c24c34c380df,0x73df32d73dfa73df,0xdf3b73dfc9f1c4cc,0xc2df34c0df23f973,0xf93df0606d43df05,0xf6baef2df344df1a,0x1df4b020230f901d,0x901df6b10222df90,0x2f2d2b06b30f130f,0xc82b8aeb3df46b4f,0x2b86bc3df5c3df4c,0xdf41b4f2f1983df8,0x04f41e43df48ba83,0xdf1783df883df42b,0x44df83ced404f683,0x13ced3c6f84df8a6,0x0a11b1fc180493df,0xb15b984df593df1a,0xfe93df1bbb93df1b,0x1f1df17c1b16f52d,0x493df4ca4cd7f64c,0x94df94c5a4df64c6,0x7f4c64c693df34cd,0x1010e52df6e93dfd,0x21b01fc11b6c2df6,0xc93df06793df1a4a,0x2ba0ed801b0bb016,0xd8a003df744df1a0,0xfed675f094df060e,0xf122b22b1ed8f43d,0xfa80062dfed04a3d,0x6194dfabda1bb24d,0x3c4ba0ba3df1bda4,0xb2cc1f2ba2b8051f,0xfea3dfc1f51f38f2,0x1f51f2b390df322d,0x0dd7f21670162dfc,0x2df0d1210dbf2df1,0xd80a0a080d7f9cbf,0xf0d6acf294df0600,0x210b3df0dd7f053d,0x87cf80262df0dd7f,0xb0df2b9e0df2b82b,0xd09b3df70c3df2b8,0x42dc0fc24df42b88,0xdf4b1fd24dfbf1df,0x4b1f4c0f2b8d6653,0xb2da2c3df1d3df48,0xb3df466c3df48cc2,0xdf8a4b1fab3df3bb,0xfebf8bba983dfc24,0x0ec153dfbb5b944d,0xecbbf80df8ccbbec,0x3dffb42c3df3b4a4,0xb0fb3df4be2df8a6,0xf3b08bbfc3dfec8b,0x2b2185b1bffb9c3d,0x464df2c3df2814ec,0x0dc83dfb83df1820,0xdf1c3df226f7f1df,0x53df0d93fc4f4c54,0xf0d10d0b3df10d12,0xec2b2727a4ec0d93,0xdf293f0dab6b7a87,0x362df0d03d1dfac3,0xfa83dfd24df02412,0x06ef1df86d2f944d,0xb1c3df466b0f3f4b,0xdf046c3dfce2df03,0xb9b8bb0a9c3dfdc3,0x3df40c4df1d3df22,0xa44dffb3dfad3c88,0x9f8f1df6ad203df0,0xdf282b3df085f645,0xf83df820794df6c3,0x6093df193dfe83df,0xf6f3f69b6ad353df,0x22b24245b3df6b3d,0xdf0ec3df9b04042b,0xc3df2adcc3df6823,0x2df6a33dfb33dfaa,0xf9b09b83c3df0446,0x0a484b2df66b4f2d,0x3df0e24dfab3df4c,0xfc3dfec4c683df64,0x3087f9f1df69b4df,0x94df99c3df7c3df8,0x6393df293df3890e,0xdf6f3f6a3ec453df,0x9b3df0ec7b3df8b3,0xf43cc3df60de2dfa,0x3df39cfac3df8c3d,0xdf6ec0d3df5dec67,0x8a87c2df6a0a0562,0xbb9cec783dfbb3df,0x5bdc3df897faf1df,0x2a0dfbbec553dfbb,0xdf5bbb6b2b6becbb,0x6b0d3dfec806fec3,0xdf6b403df2ba3cbb,0xbae9f2b8bbc2b201,0xf2f201df6be03df2,0x76bbcf2b4cf422df,0x2ba2b06b4cf4d3df,0x02df201df6b303df,0xf6b3cc81df2b4cf2,0xf6b4cf5d3dfa201d,0x4df2a2b802da201d,0x2df2d6ba503df0c4,0x94df0401df2dbc30,0xa2da753df2d6d4f3,0xb2b24242d401df2d,0x01df6d3dfa2d6b26,0x4df7d3df1b0a26b4,0xc1b483df843df0f2,0x4df05bbbbcfbfbbe,0x3dfb93dfbb696f49,0x2dfbbf60df6bec85,0x6bec9a1dfbb69f52,0x6beccaf8d3df5bbb,0x743df9d3df893df0,0xdff60df6bec583df,0xec48fad3df69f502,0xfbd3df69ff60df6b,0x3dfbcf60df6becda,0x83df943df8e3df99,0x6c603dfae3df63f3,0x3b3df6c0afde3df6,0x5e3dfb13df12f63f,0xafee3df6d63df50f,0x23df0f3df50f63fe,0xf6fe3df63fa23df9,0xf034df41b089bf50,0x0d44df4b9f1ba43d,0xf3df4686b9f703df,0x600b06f3df64b9f5,0xf2bdf0df61b862df,0x0df2b62ba2b8803d,0x72b622df4b3df6df,0xd94f962df60cf3df,0x0cda03df0e44df2c,0x6bc602df680a0a08,0xb5b3dff03df953df,0xf3dfcd22b2022b22,0xd69a62df104df60e,0xf29b2b3dfb03df2c,0x3df262b6702df2e0,0xd94f265af6b3df01,0x2cd004df60ff3dfc,0xf2009fb62dfc33df,0x003f65b2df265f2d,0x3df0134df304df1b,0xa0a08061b283dfb4,0xa53df6bc802df680,0xe80df7b3df6e80df,0x04df6ee2df404df0,0x0000c62df6e80df7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[JB,Jd,Ja,Jb,Jc,Jf,Je,Jg],[JJ,Jd,Ja,Jb,Jc,Jf,Je],[JJ,Ja,Jb,Jc,Jf,Je],[Jd,JP,Ja,Jb,Jc,Jf,Je,Jg],[Jd,Q3,Ja,Jb,Jc,Jf,Je,Jg],[Jd,Ja,Qw,Jb,Jc,Jf,Je],[Jd,Ja,Q4,Jb,Jc,Jf,Je],[Jd,Ja,KQ,Jb,Jc,Jf,Je],[Jd,Ja,YL,Jb,Jc,Jf,Je],[Jd,Ja,YO,Jb,Jc,Jf,Je],[Jd,Ja,Jy,Jb,Jc,Jf,Je],[Jd,Ja,Jb,VE,Jc,Jf,Je],[Jd,Ja,Jb,J2,Jc,Jf,Je],[Jd,Ja,Jb,YU,Jc,Jf,Je],[Jd,Ja,Jb,QA,Jc,Jf,Je],[Jd,Ja,Jb,QC,Jc,Jf,Je],[Jd,Ja,Jb,Xm,Jc,Jf,Je],[Jd,Ja,Jb,Kc,Jc,Jf,Je],[Jd,Ja,Jb,Xp,Jc,Jf,Je],[Jd,Ja,Jb,KA,Jc,Jf,Je],[Jd,Ja,Jb,Jr,Jc,Jf,Je],[Jd,Ja,Jb,K3,Jq,Jc,Jf,Je],[Jd,Ja,Jb,K3,Jc,Jf,Je],[Jd,Ja,Jb,Kd,Jc,Jf,Je],[Jd,Ja,Jb,Jq,Jc,JM,Jf,Je],[Jd,Ja,Jb,Jq,Jc,Xt,Jf,Je],[Jd,Ja,Jb,Jq,Jc,Jf,Je,Jh],[Jd,Ja,Jb,Jq,Jc,Jf,Je,Jw],[Jd,Ja,Jb,Jq,Jc,Jf,Je,KN],[Jd,Ja,Jb,0xff00ff0033003300,Jc,Jf,Je],[Jd,Ja,Jb,JL,Jc,Jf,Je],[Jd,Ja,Jb,JL,Jc,Jf,Je,Jh],[Jd,Ja,Jb,KS,Jc,Jf,Je],[Jd,Ja,Jb,KS,Jc,Jf,Je,Jg],[Jd,Ja,Jb,Jc,JM,Jf,Je,Jh],[Jd,Ja,Jb,Jc,JM,Jf,Je,Jg],[Jd,Ja,Jb,Jc,Ji,Jf,Je,Jh],[Jd,Ja,Jb,Jc,Jf,Je,Xw],[Jd,Ja,Jb,Jc,Jf,Je,J7],[Jd,Ja,Jb,Jc,Jf,Je,Xx],[Jd,Ja,Jb,Jc,Jf,Je,Ke],[Jd,Ja,Jb,Jc,Jf,Je,Zt],[Jd,Ja,Jb,Jc,Jf,Je,Xy],[Jd,Ja,Jb,Jc,Jf,Je,Vf],[Jd,Ja,Jb,Jc,Jf,Je,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 1316 [0x3a34c234df31c4df,0x0df902df33dd83df,0xdf6e80dfb53df6e8,0x05c7b003f36af8b3,0xf56f504df804df1c,0xdf3630604df3904d,0x34df014df1b0a8c2,0xfa1b083dfd43df03,0xad03df0f44df114d,0xdfc93df6bca02df6,0x60df6b113df6ac53,0x3df214dfa722df6e,0xa93df06b66b66bc1,0xa183dfc43df314df,0x60df6bc03df414df,0xf514dfaf3fb02dfe,0x6bf3fe60df6bd13d,0x4c34c66bf3fe60df,0xd2df9b3df07763df,0xaf70f822df3b0dfe,0xab4dfe7f4c4b0707,0xdf70f4c3b0df7d4c,0xdf34c0a4df94c6a4,0x0fe7f5d04ca4cf73,0xf1010d62df3b0df7,0x3a393a89c2df3b0d,0x60df4c64c0c073df,0x4df34cf14df94c35,0x34313d14df1c4ce1,0xf261a3df211b311f,0xdf213df415f6a43d,0x24248b0f922dfdd0,0x215fb0fdd0df80b8,0x0f15f023df4064df,0x80b4b0fdd0df8a4b,0x2dfdd0dfb0fdd0df,0xb2b16bed6bed0b07,0xdf1a1c1dfeb4df26,0x261ed2ba223df164,0x2524df16faf594df,0xdf27279c0d9c4b6b,0x9ca9c89c2c1dffb4,0xdf5c1df9c62f51df,0xdf924df2372dff51,0xd21dfa6a5a3df3e1,0xd21dfa2a7d2a22df,0x8a364df2b216fa62,0xd80a24df786694df,0xdf282b282b242482,0x64df2c0f3c1df0c4,0x2d2b2dc0f423df44,0x4df2b1fccbce32df,0xfc0f2d88d460bf79,0xd2472df2db1fe24d,0x803df268a3df7248,0xdf5e0df2b1cb3df6,0x1a1a181dd13c2b22,0x2df5e0dfdd5e0df8,0xe53df5bd93dfdd67,0xb5baa3df9a3df00f,0xef0df8a85b703df0,0xba14df00f5bc22df,0xf863df1b064df0b1,0xf41fef0df8a8963d,0x41fef0df80b8a34d,0xfef0df41fef0df8a,0x1b164dfabd0b772d,0x4dfabda4bc34df1a,0x403dfa6a2b4ba689,0xfd22df131dfdb3df,0xfa3c8af031df690d,0x31dfa6994dfa131d,0x46b4df51f2b0d2b1,0xecf2b2cc1f2ba2b8,0x2c044df4972dfc1f,0x8103dfcc687d4c1f,0x1f186a94df87d3c0,0xa3df7d01f1063df0,0xf003df101fda3dfc,0xfe22dffd0df81801,0xa7b4df7dccf01f92,0x7d81892f144df17d,0xf192ffd0df88b4df,0x0df627fac1dfb94d,0xfd0df1818a72dffd,0x44df49c1b264df9c,0x3c0d86c94df89c04,0x2610d81a1a181d7f,0xb72df0d637fd94df,0xcbbecbbabb2abf12,0x4df1bb14dff13dfe,0x63dfff2df464df84,0x4df5bbb8a8c63dfb,0xdfec8cca80c1dfa4,0x5bbbbcf32dfbb9b4,0x47f2bfe94dfb44df,0x1a7bba8a8c72dfbb,0xf18354df1ddd54df,0xdf2dfcc68710154d,0x54df8ae7f08fd2df,0x94df8e7f0054df12,0xdf7a13dfe7f2b86f,0xc3df86cf2df76fa3,0x2df1e0df80e2df10,0xcce7f3cdcf7a2ff2,0xf1e0df8ab4dfe7f8,0x3bf10a4df554dfa2,0x818e72df1e0dfa2f,0xe23df10c121e0df1,0xa287da0c16b254df,0x20dcd3df1a2df23d,0x6b354dfe23df17d1,0xb21d6a2df23da281,0x9b054df243df20c1,0x282df2dd0cd8f262,0xf23d21854df7e1df,0x0c4c380df21d6b2d,0x0f2df154df243df2,0x4df382df2657f2dd,0x01611d2df23d2195,0xdf214df121431df1,0x754df1dd10d12514,0xd2df13d12ef2df1a,0x2dfcc6810202add7,0x0f8a584df83c089e,0x8fd040430f830f83,0x4081e2df7e2dfcc6,0x4df89b70ffd854df,0x4df8a684df870fc6,0x70f6cfbc86870fd6,0x3df4504b04b070f8,0x3c3df028e2df522b,0x8f70f0cf6cf2e2df,0x270f9b70f254040b,0xc784df50c0470f25,0x23dfe64df623df50,0xf2fdb64df70f6cfb,0x6cf2e33df5fda64d,0x1b470f142df042df,0xf9470f582df6cf9b,0xf9b820f64df29b77,0x688c0df487b2df6c,0xf88c0df086e2dfcc,0x74df9a0df81be74d,0xdf8bc868388c0df2,0xcf74df39a0df89a0,0x174df374df305034,0x3bb4df5d8c0df634,0xa31ca242df36300f,0x2383cc3830474df3,0x84dfd23df20c123c,0xc64df29b043df211,0xb0f4b0f2a2df269b,0x8b2df22d29b8229f,0xf1cf501df36d3dfa,0x1f52404df7bf6fb0,0x0f501dfa7da4c129,0xfa6a2a2121184dfb,0xdf3ab0f3a2df501d,0xdf501dfa33f9ad74,0x163df5b1ac2dfbc2,0xdf8d3dfec3df9b0c,0x32df0b0df69b2bd3,0xf3dfff3df07f41f2,0x3c9b1b15ba4f55be,0x0b10b1173df9b29b,0x4df41f0c9b0c9b1d,0xc92df0b0df9b0cdb,0xf9b6d64dfe64df9b,0xf99b41f5a2df0b0d,0x384df484df9b2f1d,0xab2df0b0df9bb4f2,0x6baa54df4619b2df,0xb594df41b01a4df6,0x4df4a66b273df0b1,0xa2ba66bf23df0a89,0xdf0e0df6b513df2b,0x0b9af32f2b32f332,0xb3c8be9f92b3f3df,0xfa2a4df32f0e0df6,0x33df0ba994df9a32,0x084df76a0e0df6b0,0x2df6373df9c1b060,0xdf0c2b9c6a9c8098,0xfce0df3e2df2b4c3,0xf9f3dfaaf60f432d,0x0c3c2c38f92b8f3d,0xbbf60fa82dfce0df,0xa1f2df89a98964df,0xdfa4b04b01bce0df,0xf3dfa61f532dfc21,0x1df473dfa1b0916a,0xba060884df72b8c2,0x2b80b82df6233df2,0xfed0df4b02022b6a,0x675f06bf3df0632d,0x9130fa14a4df30f1,0xf333df0ab94df1a0,0x30f830fc82dfed0d,0x1df3c68ed0df92f8,0xdf5a4df60984df60,0x433df0ad94df2601,0x080a080cbfd82df6,0x000001bbc7a2df6a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf,Je,Km],[Jd,Ja,Jb,Jc,Jf,Je,K6],[Jd,Ja,Jb,Jc,Jf,Je,Jh,Jw],[Jd,Ja,Jb,Jc,Jf,Je,Jh,Vi],[Jd,Ja,Jb,Jc,Jf,Je,Jg,Jw],[Jd,Ja,Jb,Jc,Jf,Je,Jg,QG],[Jd,Ja,Jb,Jc,Jf,Je,Jw],[Jd,Ja,Jb,Jc,Jf,J7],[Jd,Ja,Jb,Jc,Jf,Jh,Jg],[Jd,Ja,Jb,Jc,KT,Je],[Jd,Ja,Jb,Jc,Vd,Je],[Jd,Ja,Jc,Ji,Jf,Je,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 865) (nx := stop_x_8) (decHints stop_P 379 [0x4dfd2f6f3f61c4df,0x0600a0df0e13dfc5,0x573df01b794df91b,0xe94df9d2f600a0df,0xf68e82df6533df0a,0xf4b02b02b8bc8a2d,0x0c8f70f732df4b0d,0x9b03c6d3f06df3df,0xa06a4df70f4b0df0,0x0df633df0a0a4df9,0xb870f870f092df4b,0xf28bc9a2df4b0df9,0xf20c343df20c560d,0xf6f2dfa64df9392d,0x6bb2df2f7f9b674d,0x614df2ad8f2d2df2,0x43df21b0f9530f26,0xf64df2543df9b0c1,0xf26cb2df2b41df9b,0x8c3df0c2829f8d2d,0x04df9dd832df97b5,0xc254c0c69f04df25,0x3df32e14df94cdd0,0x60f90c2cb4df0cc7,0x8f2df174df592df9,0xcc2df9f7f9a774df,0x7b4cd70df3d2df96,0xf941f932dfb21dfa,0x14df714dfa5b604d,0x973df9141f9a6a38,0x3a61fa0be73dfa4c,0xc2df9b21dfa474df,0x0c28900f9d2df96d,0xdff7f4e2df2ac3df,0x26e04df2e5fdda32,0x60df24c24c0c640f,0xf7f343df0cc73df5,0x2a28874dfdd792df,0xc4d2dff7faaf2df8,0x613df2ba2b57fddb,0xf3dfb32df0e0df6b,0xa0e0df6b3cf9f2b4,0xe0df6b133df3a4df,0xcc3df0c263df64c0,0xc32df370df5e2df6,0xf6c3f9104df004df,0x0c631f9704df804d,0x70dfe63df184df4c,0x73df1b9f14df4c63,0x3dfdb4df0cd73dfa,0xfa92df370df10f44,0xf374df7f2df9b64d,0x70df9f2dfd1f274d,0xec2dffc2dfdb2df3,0xae54df1b6c0c4c0c,0x23df6b6ca4df1b6b,0x2bbc6bdcda4dfacc,0xe3dfbc6b913df2ba,0xfac6b3cf4ff2fdc4,0xbe93dfbc6bdcea4d,0x0df0d3df5d663df5,0x4df53f41fd32df27,0x1f270df5d72f5b90,0xcb4dfd14dfdb4df4,0xf270df5db73df66f,0xd65d6bb4df5de92d,0x0000a0d2df270df5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 230 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jt,Jd,Ja,Jb,Jc,Jf,Je],[J5,Jd,Ja,Jb,Jc,Jf,Je],[JK,Jd,Ja,Jb,Jc,Jf,Je],[Jl,Jd,Ja,Jb,Jc,Je],[Jk,Jd,Ja,Jb,Jc,Je],[JN,Jd,Ja,Jb,Jc,Jf,Je],[JC,Jd,Ja,Jb,Jc,Jf,Je],[JH,Jd,Ja,Jb,Jc,Jf,Je],[JO,Jd,Ja,Jb,Jc,Jf,Je],[Jx,Jd,Ja,Jb,Jc,Jf,Je],[Jn,Jd,Ja,Jb,Jc,Jf,Je],[JT,Jd,Ja,Jb,Jc,Jf,Je],[JS,Jd,Ja,Jb,Jc,Jf,Je],[Jj,Jd,Ja,Jb,Jc,Jf,Je],[Jd,JP,Ja,Jb,Jc,Jf,Je],[Jd,Ja,Jb,Jq,Jc,Jf,Je],[Jd,Ja,Jb,Jc,JM,Jf,Je],[Jd,Ja,Jb,Jc,Ji,Jf,Je],[Jd,Ja,Jb,Jc,Jf,Je,Jh],[Jd,Ja,Jb,Jc,Jf,Je,Jg],[Jd,Ja,Jb,Jc,Jf,Je,KN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 230) (nx := stop_x_9) (decHints stop_P 884 [0xf60c31f63c6642df,0x6f82fe1f66b8cf71,0x3f664f9cf23f74f5,0x9f43f666fd1fe1f3,0x12df902df3cbb3cc,0xdfa22df3c6b3c0c8,0x0df3c61b10f3c4e0,0x0df76f84f35f2bd7,0x4fd70df63c6b3f4e,0xe0df10f4e0df45f9,0xfb4f68cf810f25f4,0x8212df38f3c8802d,0xdfacf00f3c75f72f,0x0df10f00f44f8912,0xf600f86f628f6b7c,0xf6c3f7c0df86b8d3,0xc0df86b865fc4f00,0x7c0df86b885f10f7,0x0f6b655f7c0df10f,0xf68fa7f0afd4f6c1,0xf695f48f78fa6f96,0x8f58fb6fa7fb3f88,0xf6cd4fbcc3fc6f69,0xf3af4afbc702dfe6,0x5fa0f5afbc6c9dbc,0x2af1af6c9dd6f6cc,0xdf9dc9f6ca0f6c6b,0x0fb5f6bd5fe4f9a1,0x5f8af6b9d25f6afa,0x5f6ba0f7af9da8fa,0xdf6b3c312df6b6c5,0x6b342df6c6b0ca12,0xf5fa6c6b6c6232df,0x6fbaf66c17f6bf4f,0x66b606fa6c53f6b7,0x302df202df3c6c6b,0xdfe51df6b0cb12df,0xf142df332df6b442,0xfdaf6bcaf2ba2b10,0x9cff2f32f48fe51d,0xafae51df6b3c6b3c,0xfcf0ce51df6b32fe,0x6f3c1df412df9c3c,0x6b9c27fac1df63c1,0xf9c66cf12df9cc8f,0xc0c6c671f40f432d,0x37fcaf2bf1bff0f6,0xaf6cf0f35f47f66c,0x1df3c63cd3f3bf61,0xd12df3c6b3cf0f7f,0xf2b6532df3c301df,0xf301dff4f2b4bff0,0xc0c3c56fc1f60f96,0xf60fe4f301dff0f3,0x27f8301df65f2d1d,0x8512dfa3c849fabd,0xf490df0c6b3caecf,0xf61f44f8632dfa61,0x57f8f0f3d1dfbdd8,0x61f58f490df853fa,0x490df8a8f0f66fbd,0xf0f6b0c45fe8f61f,0xfa8a8a8fa5f490df,0x12df2b51f63c490d,0xb7bf6bf0c16ffafc,0x66c612df2be5f6b2,0x3c631f91f732df2b,0xffd1df2b0af8bf6c,0xdf2b6c67f9bf2b51,0xc3d1df09f51f62e1,0x6d6f6c63e1df51f6,0x9fed7bf886f4e1df,0xf7e1df7d6b5f1df1,0xf5cf3c7decf8e12d,0x0f72f8832dfbbf30,0x837fed7d67fed3c3,0x4fed30f95f5cf86b,0x6b3c6b3c7d77f3c6,0xf86b830fcbf3c5cf,0xb5f5cf30fdbf7d5c,0xf3c6c3c5cf6b86b8,0xf1df3c6b3c0c022d,0xc6c3c6932df3c6c1,0x7f6cd8f2f1dfd7f3,0x39f6c5f6c63f1dfd,0x2dfbf1df3c86b28f,0xfec3c0f1df7bf871,0xf6cec27f8122dfeb,0xa32dfef1df6d4ff9,0x6b6cec8bf6c68cf8,0x84bf26fec6cf3f6c,0x9f68ccdaf6baf1df,0x6c57f897f6b884f5,0x6b62af6cf3f87fec,0xf2be7fabf3c63c68,0xdf817f6baf1df81b,0xc74f7cf70fa6f3e0,0x0df5cf3c0c422df3,0x3c6b3c6b32df3c3e,0x12dfe7f3e0df86b8,0x86b8d5f3e0df70f0,0xfd1df0d3c3e0df6b,0xf0d9f1df8f1dff0f,0x0dff5f26f16f5c1d,0xcf0f82f0ddd68f76,0x0df77f522df3c0c3,0xf0f3cdd722df3c76,0xb622df322df222df,0x60dfecf0bf0c1df6,0xd9f042df822dfdd7,0xfdd9a1df760dfa4f,0x2d3c760dfc4f922d,0xf6fbf6b2bf2da9bf,0xc23f2db0f78f5a0d,0x6b5cf6b3ca522df3,0xab0ff22df3c5a0df,0x0cfa5a0dff8f6b0c,0xcf5a0df6b6c6bb0f,0x5a0dfc81df6bb0fc,0xf6bf0f09fbb2f1df,0xc6b6602df502df97,0x1fbb41fb6f580df6,0xfce1df6b3c6bf0fd,0xb0c94f1cf41f580d,0xdf6b2cff0f6bf0f6,0x80df6b6c6b8af580,0x80dfe9f6b41fdcf5,0xf47f60c2e1df63c5,0x10f88f650dfbaf59,0x3f6a02dfb02df33f,0xf3c0c722df3c31f1,0xc10f650dfcbff22d,0xf650dfe8f1cf0c63,0xdfc32df0c242df10,0x650df5bf9d1df042,0xdfc22df85f10f6af,0x72f54f6bd32dfb22,0xb8ff6f650df1c1df,0xf0f3e1df63f1df3c,0xf98fa50df06f687f,0x6c02dfd02df43f10,0xcf012dff0f71f18f,0xf10fa50dfdbfeaf0,0xe32df3c112df242d,0xde1df29fa3f042df,0xafa50df10f2cff0f,0xdfd22dfe22df10f7,0x2c1df44f03f6bf32,0x39f0c07f9afa50df,0x0df6b3bf6a4e1df6,0x2dfe02df6b6c6f79,0x1df922dfa6c6b6f0,0x3c6b10f790df6b2d,0xa10f790dffe1df6b,0x90df6b6ad1df6b0c,0x000006b10faaf6b7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 21 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[Jd,Ja,Jb,Jc,Jf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 21) (nx := stop_x_10) (decHints stop_P 38 [0x6cf0f54f6cc9f33f,0x3fb60df03f9cf31f,0xf66ff0f40f6c10fa,0xdf8cf91f64f56f13,0xff0f71f82f10fb60,0x23ff0fb60df72f74,0x1f10f44fb60df10f,48869873917]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
def stop_x_11 := toC16 stop_d_11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_11 : 1 = stop_d_11.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1233910565584024124
def wit : Circuit := ⟨[⟨.or, [2,5]⟩,⟨.not, [4]⟩,⟨.and, [7,6]⟩,⟨.or, [1,6]⟩,⟨.and, [0,3]⟩,⟨.or, [10,9]⟩,⟨.and, [8,10]⟩,⟨.and, [0,5]⟩,⟨.or, [2,3]⟩,⟨.or, [13,1]⟩,⟨.and, [15,14]⟩,⟨.not, [16]⟩,⟨.and, [17,11]⟩,⟨.or, [12,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 2) (p1 := 6) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127821__k14

theorem PEqualNP.Outside.V_meta_127821__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233910565584024124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233910565584024124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127821__k14.upper, PEqualNP.Outside.V_meta_127821__k14.lower⟩
