import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127221__k13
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
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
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

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 14757395258967641292
def w1 := 17506321826814554866
def w2 := 14902075604643794638
def w3 := 17361641481138401520
def w4 := 17216961135462248174
def w5 := 2459565876494606882
def w6 := 18085043209519168250
def w7 := 723401728380766730
def w8 := 12297829382473034410
def w9 := 18378907569219370766
def w10 := 17365582190942810366
def w11 := 18374966859414961920
def w12 := 15986896717943201244
def w13 := 13527330841448594362
def w14 := 18374403900871474942
def w15 := 1012762419733073422
def w16 := 18441958926089912302
def w17 := 66992066674950382
def w18 := 18422818335611355050
def w19 := 18229723555195321596
def w20 := 3617008641903833650
def w21 := 18445336677350834170
def w22 := 70369817935872250
def w23 := 18432388630850633676
def w24 := 3684563667122271010
def w25 := 1083695196212432650
def w26 := 6076574518398440532
def w27 := 18445899635894321148
def w28 := 70932776479359228
def w29 := 6144129543616877892
def w30 := 1084258154755919628
def w31 := 6147507294877799760
def w32 := 3688504376926679856
def w33 := 18442521884633399280
def w34 := 12731870419501494448
def w35 := 16927600444109941482
def w36 := 4919131752989213764
def w37 := 13889313184910721216
def w38 := 3472328296227680304
def w39 := 14178673876263027908
def w40 := 11719107999768421026
def w41 := 11574427654092267680
def w42 := 868082074056920076
def w43 := 5787213827046133840
def w44 := 9838263505978427528
def w45 := 67555025218437360
def w46 := 18374686483949813760
def w47 := 18446462603027742720
def w48 := 3674993371882992384
def w49 := 281105609588650
def w50 := 1085086035472220160
def w51 := 71776849222369450
def w52 := 4543906625191097088
def w53 := 18446650250148948650
def w54 := 18446518678120772352
def w55 := 18379188984066604800
def w56 := 18446687779573189836
def w57 := 18446742978492890880
def w58 := 1080880403494997760
def w59 := 14468034567615334600
def w60 := 18014673391583296000
def w61 := 17721934948970067440
def w62 := 14754017507706719424
def w63 := 12658122850304700330
def w64 := 6124988953138320640
def w65 := 12249977906276641280
def w66 := 15046755950319947984
def w67 := 17651002172490708212
def w68 := 15914838024376868060
def w69 := 10127624197330734220
def w70 := 12587190073825341102
def w71 := 13455272147882261178
def w72 := 9982943851654580874
def w73 := 18446727516610621680
def w74 := 264913582878960
def w75 := 18446744009285042160
def w76 := 281406257299440
def w77 := 18446463633819894000
def w78 := 1030792151280
def w79 := 71777149870080240
def w80 := 18374967890207113200
def w81 := 17361640450346250240
def w82 := 1085102528146640640
def w83 := 18216212550151634124
def w84 := 17294086455919964160
def w85 := 280667522924356
def w86 := 18446537661876225092
def w87 := 71776411135705156
def w88 := 18394107449893519172
def w89 := 18446743270550667076
def w90 := 14771750628812115182
def w91 := 281251638476748
def w92 := 18446743708637331370
def w93 := 18424225710495236010
def w94 := 6148895926524396612
def w95 := 225176545447116
def w96 := 280375465148160
def w97 := 17149969068787297792
def w98 := 15982393049595305420
def w99 := 13522827173100698538
def w100 := 18442240478376099840
def w101 := 12297917687000660730
def w102 := 71776119077928960
def w103 := 12299236757356915370
def w104 := 12659524727630441130
def w105 := 18062525211377072890
def w106 := 3689348801857008432
def w107 := 18424132252006853290
def w108 := 18433176980687932620
def w109 := 3689348595698578176
def w110 := 17289300204493729518
def w111 := 18446738554676574970
def w112 := 14767247029183696110
def w113 := 4222124651642880
def w114 := 17365863605790044400
def w115 := 17294087486712115440
def w116 := 18378908608601456640
def w117 := 18379172491392184320
def w118 := 3688504170768249600
def w119 := 18442520853841248000
def w120 := 49258851080274090
def w121 := 12297829726070418170
def w122 := 67553994426286080
def w123 := 17361376567555522560
def w124 := 14757448241684217084
def w125 := 14974412466062085324
def w126 := 17348130476094714048
def w127 := 47851476196393130
def w128 := 57421771435671756
def w129 := 6148820867675914240
def w130 := 18374966857988876800
def w131 := 70369819361957370
def w132 := 18445430505206404432
def w133 := 18446744069414584320
def w134 := 18229723553780508840
def w135 := 4244438268
def w136 := 12369980804383309824
def w137 := 18446744072277895850
def w138 := 18446555322781750356
def w139 := 18159916695802936324
def w140 := 12297829383887847166
def w141 := 18229723550967398652
def w142 := 18446739697137875972
def w143 := 286823001334939648
def w144 := 18446463676769566970
def w145 := 18229723550967136504
def w146 := 70369822164057342
def w147 := 12297829383899119530
def w148 := 6148914326164296960
def w149 := 18084767257870336000
def w150 := 18422818334202047402
def w151 := 4278255360
def w152 := 17578658688232845552
def w153 := 18085042135777344000
def w154 := 286545898634871802
def w155 := 18446739679958006784
def w156 := 18422818331372421890
def w157 := 18445056301885686010
def w158 := 22799447349067770
def w159 := 18229723550956388436
def w160 := 17361658016762494970
def w161 := 4289396650
def w162 := 17364456273855836410
def w163 := 18230286513738808574
def w164 := 18374966855187038976
def w165 := 4244569342
def w166 := 18230286509510885630
def w167 := 12321567469155057748
def w168 := 18085032171453214960
def w169 := 18374401693258284284
def w170 := 18445336634401161200
def w171 := 12297641736777957120
def w172 := 12297641736783200240
def w173 := 67555068168110330
def w174 := 17361652519204354810
def w175 := 1152656522572926720
def w176 := 187651399417770
def w177 := 187647121205930
def w178 := 6148914669761680720
def w179 := 187651415146490
def w180 := 1081057055499923370
def w181 := 6147788769854575952
def w182 := 17578661986767729648
def w183 := 3675837796813320960
def w184 := 18379188982640192000
def w185 := 18442333180950238288
def w186 := 18379189001246473988
def w187 := 71776479855181908
def w188 := 1085090450698601476
def w189 := 18442509790005490928
def w190 := 18374311181117467306
def w191 := 18445336677283724282
def w192 := 12321755099096394490
def w193 := 18158790778715962368
def w194 := 18446556061516125440
def w195 := 12321567108377804800
def w196 := 275951648832250
def w197 := 18229445395933298688
def w198 := 278159262022908
def w199 := 18445055228143861760
def w200 := 281449206972410
def w201 := 4294639610
def w202 := 361695345157406720
def w203 := 18376093858833694720
def w204 := 18446744069430968570
def w205 := 18446468100585882880
def w206 := 18086174632754216960
def w207 := 289634435387948284
def w208 := 18445335603609009920
def w209 := 71777192819753210
def w210 := 18374967933156786170
def w211 := 18376374234298842880
def w212 := 18350759642045021866
def w213 := 214487205068538618
def w214 := 287948901242044416
def w215 := 12321473641299487486
def w216 := 18445331179792694010
def w217 := 70644695842880250
def w218 := 18229722472863562752
def w219 := 18085048707077308410
def w220 := 18084768331612160250
def w221 := 14468089757945101050
def w222 := 18389322083230547712
def w223 := 3745588589702611194
def w224 := 3689292520605548544
def w225 := 18445071720818282240
def w226 := 432065163093278970
def w227 := 360569419480498170
def w228 := 14771469222554815742
def w229 := 14701099404618943492
def w230 := 18227471721021373684
def w231 := 18374348710541708492
def w232 := 361700842715546880
def w233 := 18206079296368868520
def w234 := 18422537230001766400
def w235 := 18445320141726740720
def w236 := 18446743704359076010
def w237 := 24206478635564970
def w238 := 3689348741727466274
def w239 := 18446463333172183210
def w240 := 18182435037542415444
def w241 := 17578659787744473584
def w242 := 12321567109803889920
def w243 := 18446742977066805760
def w244 := 17216923606038006988
def w245 := 360304462947946240
def w246 := 18422817605466914560
def w247 := 4289396480
def w248 := 6076759957906455804
def w249 := 12297641735351828480
def w250 := 4293984240
def w251 := 18442521883202071200
def w252 := 18442521927583072250
def w253 := 18374967589559402410
def w254 := 18158793707883658922
def w255 := 17578660955975578368
def w256 := 18443366309563727856
def w257 := 1081724828425326336
def w258 := 4554000141936430848
def w259 := 868082022517312512
def w260 := 217020505629328128
def w261 := 18446742977061235200
def w262 := 18374967953205537450
def w263 := 18374966922413386250
def w264 := 1085102528062425600
def w265 := 3689348595698573824
def w266 := 18446648042535757992
def w267 := 18374778842926568448
def w268 := 18446462645977415690
def w269 := 12321754755499010730
def w270 := 12297829383904362490
def w271 := 18373277983784500986
def w272 := 17361657973812822000
def w273 := 4294967040
def w274 := 18085043209603055610
def w275 := 18374403899462167294
def w276 := 8607317116924941648
def w277 := 10126536909179629482
def w278 := 18446556422293378388
def w279 := 18446744072283466490
def w280 := 6126396328022201600
def w281 := 4279238400
def w282 := 18229723503655714032
def w283 := 18443084843176886258
def w284 := 1081443362038484738
def w285 := 18446705595097537792
def w286 := 3396328892856938274
def w287 := 12153149036796881064
def w288 := 17940362863843014904
def w289 := 360293467831665920
def w290 := 71495735022846206
def w291 := 18157101903085501434
def w292 := 14482108531202509050
def w293 := 18157382278550649594
def w294 := 18374950366740541440
def w295 := 18442505391958978800
def w296 := 18086450584403049210
def w297 := 18014674465325120250
def w298 := 18377781652132396810
def w299 := 4278910730
def w300 := 18446731983376610560
def w301 := 4254277713131092746
def w302 := 723401732491247370
def w303 := 18082228416801733360
def w304 := 18446649520004508160
def w305 := 6172840429334713770
def w306 := 14700029562624999168
def w307 := 18427603410216550314
def w308 := 14738310889611001770
def w309 := 18422801799987261600
def w310 := 17294102948594384640
def w311 := 17339139675023015850
def w312 := 1085102571096313610
def w313 := 23925373025976320
def w314 := 868645032600407054
def w315 := 14766965554206919918
def w316 := 865830239882972164
def w317 := 3472891254771167282
def w318 := 913681716079365294
def w319 := 1426085120
def w320 := 1085091533030360320
def w321 := 3689311212303225088
def w322 := 4294923520
def w323 := 8589302374813881600
def w324 := 6849787018337015040
def w325 := 1083695153262759680
def w326 := 6125175870115086080
def w327 := 1426128640
def w328 := 12657946198299774720
def w329 := 18379189027016277770
def w330 := 17365863648739717370
def w331 := 1080880446444670730
def w332 := 4278255530
def w333 := 3675143635608845226
def w334 := 17723336826295808240
def w335 := 18398892232440938240
def w336 := 1082287778378878720
def w337 := 12297922840961417130
def w338 := 18446742978492869120
def w339 := 71776120503992320
def w340 := 18398611118241414996
def w341 := 18422255377067868072
def w342 := 2814792717434890
def w343 := 18446463685359501564
def w344 := 18445898553562562304
def w345 := 18422724877122972330
def w346 := 17723060866057041396
def w347 := 18446556353573901636
def w348 := 795460421947099914
def w349 := 13527593556008217258
def w350 := 6129774027743515904
def w351 := 17197839236681367466
def w352 := 18446479095702163200
def w353 := 14757958217511128270
def w354 := 18446556405113509200
def w355 := 6148633211964773716
def w356 := 2531624570060940066
def w357 := 12657929705625354240
def w358 := 193144679346090
def w359 := 6148909172203540560
def w360 := 18422812838053214890
def w361 := 18062530365337829290
def w362 := 14757394382794312704
def w363 := 12659530225188581290
def w364 := 262705969688302
def w365 := 18384537154654240546
def w366 := 15924971278159633664
def w367 := 18446500132451983906
def w368 := 17654379923751630080
def w369 := 18446473641093696010
def w370 := 93458488382720
def w371 := 1085097073538173450
def w372 := 18374873400926579200
def w373 := 18374779942438196480
def w374 := 12250071364765024000
def w375 := 17577817561837401072
def s0_T := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 537625409030063990
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (255,4,[2,0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_3 : SliceProp true s1_R s1_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[3,0,1],false),(255,4,[2,0,1],false),(13107,4,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_3
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(2,0,2),(1,3,1)]),(1,[(3,1,0),(1,3,2)]),(1,[(3,2,0),(1,3,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(0,[(1,0,2)]),(1,[]),(0,[(2,0,2)]),(2,[(1,1,0)]),(2,[(1,2,0)]),(1,[(1,2,0)]),(3,[]),(1,[(3,1,0)]),(1,[(3,2,0)]),(0,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,1,0)])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4,5,6,8,9,10],[0,3,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s1_QM : List Nat := [1,8,128,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 20 20 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[5,8,4,13,16,20,22,7,11,21,10,23,24,25,27,34],[12,29,33,0,1,2,3,6,9,14,15,17,26,28,18,30],[19,31,32,35,36,37,38,39]]
def s1_d_3 : List (List Nat) := [[w8,w0,w3,w9],[w8,w0,w10,w11],[w8,w12,w3,w11],[w13,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 4 [3148585867]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 4 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w8,w0,w3,w14,w11],[w15,w8,w0,w3,w11],[w8,w0,w3,w11,w16],[w17,w8,w0,w3,w11],[w0,w3,w6,w11,w18],[w8,w0,w6,w19,w11],[w20,w8,w0,w3,w11],[w8,w0,w3,w11,w21],[w22,w8,w0,w3,w11],[w8,w0,w3,w18,w23],[w24,w8,w0,w3,w11],[w25,w8,w0,w3,w11],[w26,w8,w0,w3,w11],[w8,w3,w19,w11,w23],[w8,w0,w3,w11,w27],[w28,w8,w0,w3,w11],[w29,w8,w0,w3,w11],[w30,w8,w0,w3,w11],[w31,w8,w0,w3,w11],[w32,w8,w0,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 4) (nx := s1_x_3) (decHints s1_P 32 [11610854725456277586,12926932403735364210,16457918]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 20 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w8,w0,w4,w3,w11],[w8,w0,w3,w6,w11],[w8,w0,w3,w11,w18],[w8,w0,w3,w19,w11],[w8,w0,w3,w11,w23],[w8,w0,w3,w11,w33]]
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 20) (nx := s1_x_4) (decHints s1_P 119 [13114927494973301554,3116966898087019520,199197014642930993,3488897738119164868,2172636329764998198,8867045682157265195,483979232822170387,6565688606222565986,12951265876638438577,19654053514292]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
theorem s1_n_5 : 6 = s1_d_5.length := rfl
def s1_d_6 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 6) (nx := s1_x_5) (decHints s1_P 24 [3508590395406758995,80262404865]) s1_cfg s1_l_5 s1_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w8,w34],[w35,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w4,w3],[w36,w8,w3],[w8,w37,w3],[w38,w8,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w8,w39],[w40,w0]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w41,w8,w0],[w7,w8,w0],[w8,w37,w0],[w42,w8,w0]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 787579002338282222
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s5_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 10995706271387654296
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w20,w8],[w26,w0]]
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w8,w0,w6],[w43,w8,w0],[w8,w0,w19],[w38,w8,w0]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 1148998387256922098
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,4,[2,3,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,16,32,64,128,256,512,1024,2048]
def s7_QM : List Nat := [1,4,8,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2784]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T := 9849522676848167088
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,0,1,3]]
def s9_d_3 : List (List Nat) := [[w44,w0,w3,w11],[w45,w8,w0,w11]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T := 274437887608422350
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (858993459,4,[3,0,4,2],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (3435934515,5,[0,2,1,3],false) := mkEqSlice (src := 1) (dst := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(2694881440,3,[1,3,4],false),(1347440720,3,[1,3,4],false),(84215045,4,[1,3,4],false),(858993459,4,[3,0,4,2],false),(1431633920,4,[1,2,3],false),(3435934515,5,[0,2,1,3],false),(2863311530,5,[4,3,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1)]),(5,[]),(6,[(0,1,0)]),(2,[(0,1,2)]),(6,[]),(4,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,4,5,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,16777216,33554432]
def s10_QM : List Nat := [1,16,32,65536,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 10 10 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,4,10,3,7,6,11,12,13,9,5,8]]
def s10_d_3 : List (List Nat) := [[w8,w19,w46,w23]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w8,w19,w11,w23,w47],[w8,w0,w19,w46,w11],[w8,w0,w3,w46,w23],[w48,w8,w0,w3,w46]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 2 [228]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w8,w0,w19,w11,w47],[w8,w0,w3,w11,w23,w47],[w48,w8,w0,w3,w11,w47],[w8,w0,w3,w46,w11]]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 36 [2321605968705675296,7451037803305180052,3385704]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 4 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 4) (nx := s10_x_5) (decHints s10_P 49 [12691161414594865922,9588449484023660834,12686657811505296789,185283488]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T := 16918030148870662856
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T := 4278929889113002
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (84215045,4,[4,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (61680,3,[0,3,1],false) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3342387,3,[0,4,2],false),(13369548,3,[0,4,2],false),(84215045,4,[4,1,3],false),(2863311530,4,[3,4,2,1],true),(286331153,4,[3,2,4],false),(3855,3,[0,3,1],false),(61680,3,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(3,1,2)]),(4,[(3,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,7,8,9,12,13,16,17,18,19],[0,2,4,6,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,128,256,512,4096,8192,65536,131072,262144,524288]
def s12_QM : List Nat := [1,4,16,64,1024,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 9 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,5,4,9,6,10,11,3,14,12,13,15,7,8]]
def s12_d_3 : List (List Nat) := [[w49,w50,w0,w11],[w51,w48,w3,w47],[w52,w8,w11,w47]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w50,w0,w11,w18,w47],[w49,w0,w3,w11,w47],[w48,w3,w11,w47,w53],[w51,w0,w3,w11,w47],[w8,w3,w11,w47,w54],[w50,w48,w8,w11,w47],[w8,w0,w11,w55,w47]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 5 [554837]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 7 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w3,w11,w18,w47],[w0,w3,w11,w47,w53],[w48,w8,w3,w11,w47],[w8,w3,w11,w47,w56],[w8,w0,w11,w33,w47],[w50,w8,w0,w11,w47],[w8,w0,w3,w11,w47,w57]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 7) (nx := s12_x_4) (decHints s12_P 85 [9545678825501892832,4467870694519150147,4837608926134460443,2368917859572265762,1381253858340507650,7062234875267461457,97]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 7 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 7) (nx := s12_x_5) (decHints s12_P 45 [8147030765534773792,12828518948941201633,733541454962500608,12331]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T := 434041037028460038
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4]
def s13_QM : List Nat := [1,8,16,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w6,w19],[w7,w42]]
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w3,w6],[w7,w0,w3],[w8,w3,w19],[w42,w8,w3]]
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 4 [4112]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T := 556765999508621242
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(13107,4,[0,2,3],false),(43605,4,[0,2,1],false),(52428,4,[0,2,3],false),(21845,4,[3,1,2],false),(3855,4,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(2,[(3,1,2)]),(0,[(1,0,1)]),(3,[]),(4,[]),(2,[(1,0,1)]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,7,8,9,10],[0,2,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,256,512,1024]
def s14_QM : List Nat := [1,4,64,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,6,2,5,0,8,3,9,21,12,14,4,10,11,13,7],[15,16,17,18,19,20,22]]
def s14_d_3 : List (List Nat) := [[w22,w58,w8,w0]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w3,w6,w11,w18],[w8,w59,w3,w6,w11],[w20,w8,w3,w6,w11],[w58,w8,w0,w6,w11],[w8,w0,w3,w60,w11],[w8,w0,w3,w11,w21],[w22,w8,w0,w3,w11],[w25,w8,w0,w3,w11],[w8,w0,w3,w61,w11],[w31,w8,w0,w3,w11],[w8,w62,w3,w11,w33],[w32,w8,w3,w11,w33],[w58,w8,w0,w11,w33],[w8,w63,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 19 [4787365988293419012,1606]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 14 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w8,w0,w3,w6,w11],[w8,w0,w3,w11,w18],[w64,w8,w0,w3,w11],[w8,w0,w3,w11,w33],[w58,w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 14) (nx := s14_x_4) (decHints s14_P 99 [4704914790745836299,11797481805066806555,2604239473691869275,4612284440751026593,10018875159987911429,9331706001407236532,10439770693910115089,18355809]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 5 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 5) (nx := s14_x_5) (decHints s14_P 24 [2390058672445411875,4061179225381]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T := 13333957901770538
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (858993459,7,[0,2,4,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(286331153,4,[3,2,4],false),(858993459,7,[0,2,4,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,8,9,10,11,12,14,16,17,18,19,21],[0,2,4,6,7,13,15,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,256,512,1024,2048,4096,16384,65536,131072,262144,524288,2097152]
def s15_QM : List Nat := [1,4,16,64,128,8192,32768,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0]]
def s15_d_7 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 35 [72340172839063809,72075190519988481,44545]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T := 2170205185142300190
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16]
def s16_QM : List Nat := [1,32,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4]]
def s16_d_1 : List (List Nat) := [[w4,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w8,w4,w3],[w0,w4,w3],[w4,w3],[w5,w0,w3],[w36,w8,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 2 [0]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 5 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 5 [274960]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 574780672900204538
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s17_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s17_d_4 : List (List Nat) := [[w65,w8,w0,w3,w11],[w8,w0,w3,w11,w18]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 5 [132128]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 2 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 2) (nx := s17_x_4) (decHints s17_P 18 [144171698001813984,1970782]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T := 9006829889650602
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,17,21),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(858993459,6,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,2,4,6,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def s18_QM : List Nat := [1,4,16,64,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [151520]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T := 9114861777597660798
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64]
def s19_QM : List Nat := [1,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 3 6 2 4 1365 4095 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s19_d_2 : List (List Nat) := [[w44,w4,w3],[w8,w0,w1],[w8,w0,w66],[w8,w0,w67],[w8,w34,w0],[w41,w0,w6],[w8,w2,w3],[w8,w39,w3],[w8,w68,w3],[w69,w8,w3],[w8,w37,w19],[w70,w0,w3],[w40,w0,w3],[w71,w0,w3],[w72,w0,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 15 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w44,w8,w0,w3],[w8,w0,w4,w3],[w5,w8,w0,w3],[w36,w8,w0,w3],[w41,w8,w0,w3],[w8,w0,w3,w6],[w7,w8,w0,w3],[w43,w8,w0,w3],[w8,w37,w0,w3],[w8,w0,w3,w19],[w42,w8,w0,w3],[w38,w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 15) (nx := s19_x_2) (decHints s19_P 18 [802390081202897664,3877659]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 12 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 12) (nx := s19_x_3) (decHints s19_P 12 [196441185604656]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T := 241509215155913562
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(43605,4,[2,1,0],false),(3855,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(1,1,2)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(2,[]),(0,[(1,1,2)]),(3,[]),(0,[]),(1,[]),(4,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,64,256,512]
def s20_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 10 10 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,2,4,10,11,7,8,9,0,3,5,6,12]]
def s20_d_3 : List (List Nat) := [[w0,w3,w18,w33],[w58,w0,w3,w18]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 3 [8]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w3,w11,w18],[w8,w0,w3,w11,w33],[w58,w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 19 [12757064506539060737,266272]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 25 [6940329472287703312,30186994144769]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 17837858177900400
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3435973836,6,[3,0,4,2],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (2863311530,6,[4,1,3,2],false) := mkSlice (w := 1) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (5570645,4,[2,4,1],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (43690,4,[3,1,2],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(3435973836,6,[3,0,4,2],false),(1431655765,6,[2,1,3,4],false),(2863311530,6,[4,1,3,2],false),(858993459,6,[2,0,4,3],false),(5570645,4,[2,4,1],false),(43690,4,[3,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,3,0)]),(1,[(1,0,2),(2,0,2)]),(2,[(1,3,2),(1,3,0)]),(0,[(1,3,0),(1,3,2)]),(3,[(1,0,2)]),(4,[]),(0,[(1,3,0),(2,3,2)]),(3,[(2,0,2)]),(2,[(2,3,2),(1,4,0)]),(2,[(2,3,2),(1,3,0)]),(3,[(1,0,2),(2,0,2)]),(0,[(2,3,2),(1,4,0)]),(2,[(1,3,2)]),(3,[(1,0,3)]),(5,[]),(3,[(2,0,3)]),(0,[(2,3,0)]),(2,[(2,3,2)]),(1,[(1,0,3)]),(2,[(1,3,0)]),(0,[(1,3,2)]),(1,[(2,0,3)]),(0,[(2,3,2)]),(3,[(1,3,2)]),(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,8,9,10,11,12,14,16,17,18,19,20,21],[0,1,2,3,7,13,15,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,2097152]
def s21_QM : List Nat := [1,2,4,8,128,8192,32768,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 29 29 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[5,0,4,14,1,2,12,7,29,32,38,30,31,35,20,13],[33,15,16,17,36,37,18,21,22,25,26,27,28,3,6,8],[9,10,11,34,19,39,40,23,24,41,42]]
def s21_d_5 : List (List Nat) := [[w45,w8,w0,w3,w33,w47],[w8,w0,w11,w33,w47,w73],[w74,w8,w0,w11,w33,w47],[w8,w0,w3,w11,w47,w75],[w76,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w77],[w78,w8,w0,w3,w11,w47],[w45,w8,w0,w11,w47,w73],[w74,w45,w8,w0,w11,w47],[w74,w8,w0,w3,w11,w73],[w79,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w80,w47],[w8,w0,w81,w3,w11,w47],[w82,w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 38 [2686181948908655633,1545865365834483009,36582322344556]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 14 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w8,w0,w3,w11,w33,w47],[w45,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w73],[w74,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w57]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 14) (nx := s21_x_5) (decHints s21_P 173 [12686188547381018628,9224182534513892884,6067959723149275360,1729418642550057797,12721414679502698691,4303956559606450102,2753182663779261493,12770821036358449950,12082041799751973296,230265378963784907,12819230518191074236,229740359039286717,17010678537445463124,3311655699129]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 5 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 5) (nx := s21_x_6) (decHints s21_P 45 [7124971002092593426,1304937855221412091,3462001553665212956,12980336923]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T := 278101520482567132
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (13107,4,[3,0,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(13107,4,[3,0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,0,3)]),(0,[]),(1,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,64,128,256,512]
def s22_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s22_d_3 : List (List Nat) := [[w8,w3,w83,w11]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [4]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w8,w0,w84,w3,w11],[w8,w0,w3,w11,w33],[w45,w8,w0,w3,w11],[w58,w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 12 [107752678569248]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 4 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 4) (nx := s22_x_4) (decHints s22_P 16 [4026502144629678560,2439]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T := 4278491802448708
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (252645135,6,[0,4,1,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (61680,4,[3,0,1],false) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (13369548,3,[2,0,4],true) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (5570645,3,[1,4,2],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(286331153,4,[3,2,4],false),(252645135,6,[0,4,1,3],false),(61680,4,[3,0,1],false),(13369548,3,[2,0,4],true),(5570645,3,[1,4,2],false),(572662306,4,[3,2,4],false),(1431655765,6,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(3,0,2),(1,4,1),(3,2,3)]),(2,[(3,1,2)]),(2,[(1,1,0)]),(2,[(3,0,1)]),(0,[]),(3,[]),(1,[(3,0,2),(1,4,3)]),(1,[(3,0,2),(1,4,1)]),(1,[(3,0,2),(3,2,3)]),(0,[(1,1,0)]),(1,[(1,0,3)]),(4,[]),(5,[]),(1,[(1,0,1),(3,3,4)]),(5,[(3,1,2)]),(6,[(1,0,3),(1,2,3)]),(2,[]),(1,[(1,2,1),(1,3,1)]),(6,[(3,1,3),(1,4,2)]),(1,[(1,3,1),(1,0,4)]),(1,[(3,0,2)]),(1,[(1,0,1)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(6,[(1,0,3)]),(1,[(1,2,1)]),(1,[(2,2,1)]),(6,[(1,1,2)]),(6,[(3,1,3)]),(6,[(1,2,3)]),(1,[(1,3,1)]),(6,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,6,8,9,12,13,16,17,18,19],[0,1,3,4,5,7,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,64,256,512,4096,8192,65536,131072,262144,524288]
def s23_QM : List Nat := [1,2,8,16,32,128,1024,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 34 34 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,6,5,0,17,3,13,11,4,7,12,10,35,37,34,36],[41,15,38,40,42,43,1,39,44,14,45,47,8,19,25,30],[32,46,48,21,50,26,52,28,29,31,33,9,16,18,20,22],[23,49,24,51,27,53,54]]
def s23_d_3 : List (List Nat) := [[w85,w50,w0,w11],[w3,w11,w54,w86],[w87,w48,w3,w47],[w52,w36,w11,w47]]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 4 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w50,w0,w11,w88,w47],[w0,w3,w11,w47,w89],[w85,w0,w3,w11,w47],[w48,w3,w11,w47,w86],[w0,w3,w11,w86,w57],[w87,w0,w3,w11,w47],[w36,w3,w11,w47,w54],[w50,w48,w36,w11,w47],[w36,w0,w11,w55,w47],[w0,w11,w55,w18,w47],[w51,w90,w3,w11,w47],[w91,w50,w8,w0,w11],[w52,w8,w0,w11,w47],[w3,w11,w56,w57,w92],[w0,w11,w55,w93,w47]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 4) (nx := s23_x_3) (decHints s23_P 19 [13476102356897838003,2398390053444427]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 15 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w3,w11,w88,w47],[w0,w3,w11,w47,w86],[w48,w36,w3,w11,w47],[w36,w3,w11,w47,w56],[w36,w0,w11,w33,w47],[w50,w36,w0,w11,w47],[w36,w0,w3,w11,w47,w57],[w3,w11,w18,w47,w56],[w0,w11,w18,w33,w47],[w50,w0,w11,w18,w47],[w0,w3,w11,w18,w47,w57],[w49,w0,w3,w11,w47],[w51,w0,w3,w11,w47],[w50,w8,w0,w11,w23,w47],[w91,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w54],[w50,w48,w8,w0,w11,w47],[w94,w3,w11,w47,w56],[w8,w3,w11,w56,w57],[w8,w0,w11,w55,w47],[w0,w3,w11,w47,w57,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 15) (nx := s23_x_4) (decHints s23_P 264 [4292231784925696803,225232975666289459,126306518696050723,12912121480479879291,150220574586249496,12912119267821945120,3738007344773074448,12911876976383400752,1515744060386030341,16223391985860890965,3667525961857598801,1023906412584187219,15795713074546750885,10281973277954847286,18093496705885844254,6572634684250994315,1225261673403777041,1225332049674625312,14607903417478222893,4418246601798240194,14981]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 21 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w36,w0,w3,w11,w47],[w0,w3,w11,w18,w47],[w0,w3,w11,w47,w53],[w8,w0,w3,w11,w23,w47],[w48,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w56],[w8,w3,w11,w47,w56],[w95,w8,w3,w11,w47],[w8,w0,w11,w33,w47],[w50,w8,w0,w11,w47],[w8,w0,w3,w11,w47,w57],[w96,w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 21) (nx := s23_x_5) (decHints s23_P 548 [2531642780974854691,5414208775981638427,39573279180270371,1536292119611760780,7087281606207083026,16534217639602009365,13431516524759100080,442584639062671967,21932237266232866,6936675949004197380,1310796196257885230,1193755241010573926,7067000765838050768,3709013635467649826,1379826942347318992,16301942806682870051,2743308871088083633,1216009489768063232,3692410803718296641,2621116708607385602,12413048179687408132,4629718748999058432,2536143287888380348,234435885840670771,288852850630861603,12701281307334843716,13887335536885046464,16214096945193421596,1040402656030359729,5094486935377024064,4902964258800940080,12352033133428488048,3513656757462678979,10037402342496945052,7083096500989086939,1064045862634961985,16145426931657918788,1373934547739160848,11825911730600477697,18709952598081]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 12 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 12) (nx := s23_x_6) (decHints s23_P 51 [1973265352964842946,8233254953949488578,8384339922193687218,5383056082257869236,326619]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T := 575906589987178494
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (43605,4,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,5,[0,1,3],false),(43605,4,[1,2,0],false),(52275,4,[0,2,1],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,3,1)]),(1,[]),(0,[]),(1,[(1,0,2)]),(2,[]),(0,[(2,0,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(3,1,2),(1,3,0)]),(2,[(1,0,1)]),(3,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(0,[(1,0,2)]),(2,[(1,1,2)]),(4,[]),(2,[(3,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10],[0,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024]
def s24_QM : List Nat := [1,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 16 16 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,2,4,9,14,6,10,13,3,16,8,19,11,15,7,17],[18,20,0,5,21,22,23,12,24,25,26]]
def s24_d_3 : List (List Nat) := [[w8,w0,w10,w11]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [123]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w64,w0,w4,w3,w11],[w48,w8,w4,w3,w11],[w8,w0,w97,w3,w11],[w8,w0,w3,w11,w16],[w17,w8,w0,w3,w11],[w24,w8,w0,w3,w11],[w8,w0,w98,w3,w11],[w8,w98,w3,w11],[w29,w8,w0,w3,w11],[w8,w99,w0,w3,w11],[w99,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 16 [12890859808936694016,32995]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 11 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w8,w0,w4,w3,w11],[w8,w0,w3,w11,w18],[w64,w8,w0,w3,w11],[w8,w0,w3,w11,w23],[w48,w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 11) (nx := s24_x_4) (decHints s24_P 114 [45327442568548576,7499455501020340811,7105273594735833569,14561567732601186,1238790826844369330,9057032521122847515,16951830963942343136,12682772832968590331,17180797700]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 5 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 5) (nx := s24_x_5) (decHints s24_P 26 [6563065316876812688,135788589473727008]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T := 121036086849700270
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,4,[1,3,2],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,128,256]
def s25_QM : List Nat := [1,16,64,512,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 9 [33143744699872]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T := 9002775440522234
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1431655765,7,[2,1,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3342387,5,[0,2,4],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (84215045,4,[4,1,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (4042264335,6,[0,3,1,2],false) := mkEqSlice (src := 2) (dst := 4) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2863289685,6,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s26_B s22_B s22_L (by decide +kernel)
def s26_Z : List SliceD := [(13369548,4,[0,2,4],false),(858993459,7,[0,2,3,4],false),(202116108,3,[0,4,3],false),(1431655765,7,[2,1,3,4],false),(3342387,5,[0,2,4],false),(84215045,4,[4,1,3],false),(4042264335,6,[0,3,1,2],false),(2863289685,6,[1,2,3,0],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2)]),(2,[]),(1,[(1,1,2),(3,4,3)]),(1,[(1,1,2),(1,4,3)]),(3,[(1,0,2),(3,1,4)]),(3,[(1,0,2),(3,1,4),(3,2,3)]),(4,[(2,1,2)]),(1,[(1,1,2),(1,1,3),(0,4,3)]),(5,[]),(1,[(1,1,2),(2,1,3),(1,5,0)]),(4,[(2,1,2),(1,3,0)]),(6,[]),(4,[(1,1,2)]),(1,[(3,1,3),(1,4,0)]),(6,[(2,1,3)]),(1,[(1,1,2),(3,4,3),(1,5,0)]),(1,[(2,1,2),(3,4,3),(1,0,5)]),(3,[(2,0,2),(3,4,3),(1,1,5)]),(3,[(3,0,3),(1,4,1)]),(1,[(3,1,3),(1,4,0),(1,5,2)]),(1,[(3,1,3),(1,4,0),(2,5,2)]),(3,[(1,2,3),(3,1,4)]),(3,[(1,2,3),(3,1,4),(3,2,4)]),(6,[(0,1,3)]),(3,[(1,0,2),(1,0,3)]),(4,[(0,1,2)]),(3,[(1,0,2),(3,2,3)]),(1,[(1,1,2),(3,2,3)]),(3,[(1,0,2),(0,4,3)]),(4,[(3,1,2)]),(3,[(1,0,2),(1,4,3)]),(3,[(1,0,2),(2,4,3)]),(7,[]),(4,[(0,1,2),(1,1,2)]),(3,[(1,0,3),(3,2,4)]),(3,[(3,0,3)]),(4,[(3,1,2),(1,3,0)]),(3,[(3,0,3),(1,4,2)]),(3,[(1,2,3),(3,0,4)]),(3,[(1,2,3),(3,2,3)]),(1,[(1,2,3),(3,2,3)]),(3,[(3,2,3),(1,4,0)]),(3,[(1,0,2)]),(4,[]),(3,[(1,0,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(3,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20],[0,2,10,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def s26_QM : List Nat := [1,4,1024,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 52 52 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,9,2,7,1,12,5,13,44,14,22,30,26,4,27,36],[15,3,43,45,19,62,74,48,49,54,55,58,29,50,52,56],[57,53,10,59,60,63,75,82,83,61,64,65,71,80,32,88],[96,37,38,39,46,11,66,25,68,69,70,72,73,33,92,94],[95,35,99,40,42,51,8,24,67,76,77,78,79,31,84,87],[91,93,97,98,107,111,112,115,47,81,85,86,89,90,34,100],[101,105,106,108,109,110,113,116,6,16,17,18,20,21,23,28],[102,103,104,114,41,117,118]]
def s26_d_4 : List (List Nat) := [[w32,w8,w11,w100,w73],[w32,w101,w11,w33,w47],[w102,w32,w8,w3,w100],[w79,w32,w8,w3,w47],[w32,w103,w3,w11,w47],[w32,w104,w3,w11,w47],[w102,w101,w0,w33,w47],[w102,w0,w105,w33,w47],[w79,w106,w8,w3,w47],[w3,w11,w107,w108,w47],[w79,w109,w8,w3,w47],[w110,w3,w11,w47,w111],[w104,w112,w3,w11,w47],[w109,w104,w3,w11,w47],[w113,w0,w105,w11,w47]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 15 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w32,w8,w11,w33,w47,w73],[w74,w32,w8,w11,w33,w47],[w102,w32,w8,w3,w33,w47],[w32,w8,w3,w11,w100,w47],[w32,w8,w3,w11,w47,w75],[w76,w32,w8,w3,w11,w47],[w113,w32,w8,w3,w11,w47],[w32,w8,w3,w11,w47,w73],[w50,w32,w8,w3,w11,w47],[w102,w32,w8,w3,w47],[w79,w8,w0,w3,w33,w47],[w76,w8,w0,w3,w11,w73],[w102,w8,w0,w33,w47,w73],[w79,w8,w0,w33,w47,w73],[w8,w0,w11,w100,w33,w73],[w76,w8,w0,w11,w33,w73],[w101,w0,w11,w33,w47],[w74,w102,w8,w0,w33,w47],[w104,w0,w3,w11,w33,w47],[w8,w0,w3,w55,w33,w47],[w102,w8,w0,w114,w33,w47],[w102,w8,w0,w115,w33,w47],[w102,w8,w0,w3,w47,w75],[w102,w8,w0,w3,w80,w47],[w102,w8,w0,w3,w100,w33],[w76,w102,w8,w0,w3,w33],[w76,w102,w8,w0,w3,w47],[w8,w0,w3,w11,w100,w75],[w76,w8,w0,w3,w11,w75],[w106,w8,w3,w11,w47,w75],[w82,w8,w0,w11,w47,w75],[w79,w8,w0,w3,w47,w75],[w76,w8,w0,w3,w80,w47],[w103,w0,w3,w11,w33,w47],[w0,w3,w11,w116,w107,w47],[w8,w3,w11,w116,w108,w47],[w8,w0,w11,w116,w47,w73],[w8,w0,w11,w117,w47,w73],[w118,w8,w3,w11,w119,w47],[w8,w0,w11,w119,w47,w73],[w102,w8,w0,w3,w119,w47],[w109,w8,w3,w11,w47,w73],[w82,w8,w0,w11,w47,w73],[w79,w8,w0,w3,w47,w57],[w106,w8,w3,w11,w47,w73],[w101,w0,w3,w11,w47,w57],[w102,w101,w0,w3,w11,w47],[w8,w0,w3,w80,w47,w57],[w8,w0,w3,w80,w47,w75],[w104,w110,w3,w11,w47],[w104,w0,w3,w11,w47,w111],[w104,w0,w3,w11,w93,w47],[w120,w104,w0,w3,w11,w47],[w104,w0,w3,w11,w47,w57],[w102,w104,w0,w3,w11,w47],[w102,w8,w0,w3,w55,w47],[w50,w109,w8,w3,w11,w47],[w109,w8,w3,w11,w47,w75],[w82,w109,w8,w3,w11,w47],[w102,w109,w8,w3,w47,w57],[w102,w109,w8,w3,w47],[w8,w0,w81,w11,w47,w75],[w121,w0,w3,w11,w47,w57],[w102,w82,w8,w0,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 134 [16934591139937009724,3169133686994172779,3529447774946878912,14394104612249651983,6670689171072012838,4637439536283780533,17031299660370411676,1098948694981877551,2867034478481182219,6567098944516859314,18164127443397094553,12338188435685188601,410437613316731104]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w122,w8,w0,w114,w11,w47],[w102,w103,w0,w3,w11,w47],[w102,w0,w3,w105,w11,w47]]
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 15) (nx := s26_x_4) (decHints s26_P 4 [2361207823]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ s26_d_5_1)
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 s26_l_5_1)
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 67 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w32,w8,w3,w11,w33,w47],[w32,w8,w3,w11,w47],[w8,w0,w3,w11,w33,w47,w73],[w8,w0,w11,w33,w47,w73],[w74,w8,w0,w11,w33,w47],[w50,w8,w0,w3,w11,w33,w47],[w102,w8,w0,w3,w33,w47],[w8,w0,w3,w11,w100,w33,w47],[w8,w0,w3,w11,w100,w47],[w8,w0,w3,w11,w33,w47,w75],[w8,w0,w3,w11,w47,w75],[w76,w8,w0,w3,w11,w33,w47],[w76,w8,w0,w3,w11,w47],[w113,w8,w0,w3,w11,w33,w47],[w8,w0,w3,w11,w47,w77],[w8,w0,w3,w11,w116,w47],[w45,w8,w0,w11,w47,w73],[w8,w0,w3,w11,w119,w47],[w8,w0,w123,w11,w47,w73],[w8,w0,w123,w3,w11,w47,w57],[w102,w8,w0,w123,w3,w11,w47],[w8,w0,w3,w11,w47,w73,w57],[w102,w8,w0,w3,w11,w47,w73],[w8,w0,w3,w11,w47,w73,w75],[w79,w8,w0,w3,w11,w47,w73],[w79,w8,w0,w3,w11,w47],[w101,w0,w3,w11,w47],[w8,w124,w3,w11,w47],[w8,w0,w3,w11,w80,w47],[w8,w0,w3,w80,w47],[w74,w8,w0,w3,w11,w47,w57],[w74,w102,w8,w0,w3,w11,w47],[w104,w0,w3,w11,w47],[w8,w125,w3,w11,w47],[w8,w0,w3,w11,w55,w47],[w50,w8,w0,w3,w11,w47,w57],[w102,w50,w8,w0,w3,w11,w47],[w109,w8,w3,w11,w47,w57],[w109,w8,w3,w11,w47],[w8,w0,w81,w3,w11,w47,w57],[w8,w0,w3,w11,w47,w57,w75],[w78,w8,w0,w3,w11,w47,w57],[w82,w8,w0,w3,w11,w47,w57],[w82,w8,w0,w3,w11,w47],[w102,w8,w0,w3,w47,w57],[w122,w102,w8,w0,w3,w11,w47],[w102,w8,w0,w3,w114,w11,w47],[w8,w0,w3,w114,w11,w47],[w113,w102,w8,w0,w3,w11,w47],[w102,w8,w0,w115,w3,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 67) (nx := s26_x_5) (decHints s26_P 905 [2306377375728025094,5547285759972851936,16151705888053267548,3317396507654626913,3101508631646488556,1043952033066702512,13622552212211319868,15051369705113456469,1950062007049863453,17091766155358581105,7722266112557514069,1089875180206267536,4251417550528844016,13839225960336929598,1946116957042441951,5845459076044894459,2045133525306055452,5910132302265654030,13165458889003511376,7722848704414106818,3117088398387622431,8914818335256806404,15057155677819687900,19770582278266639,3243472660084162596,1023929840531881259,7722298370226778143,2323929294219621644,16222652137852698882,17312225516375437665,1174612743081902145,795847428399223312,3683400439146049826,1964169089658200576,2234349335828431876,16243076837777547797,3671330163709268465,1091285838239767330,12704918710530471683,1107165036095541282,7483870996188683380,483296934239467023,8507148027957357532,2382987044184369934,14014119854150128145,2382986041312312359,1360230001816874321,2390813396957143314,2528232640846306817,2450523561316844579,2387755710852329715,2531900563552014867,4824219495202693923,31792423579140895,267998768188817963,1050798426218957763,15510225553411757041,6814395996899844342,15433674644047863761,187914412863025910,2163176074985249566,323528919166552957,7734100041250053380,3505541174466310325,8282489289883973915,2207942536979230779,17339404887950267122,3072244438669139873,3397437199252103648,3111718107037511176,1133724800120336171,3654513811790230069,2259624638251424546,197247989160185196,10199821431819273909,16195490398201645835,2279366808930517234,17344223542182542267,1084153714417267394,322305963620103801,516512455454324484,13339433654006448656,268878700691066705,17763267]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 50 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w8,w0,w3,w11,w33,w47],[w45,w8,w0,w3,w11,w47],[w8,w0,w123,w3,w11,w47],[w8,w0,w3,w11,w47,w73],[w74,w8,w0,w3,w11,w47],[w50,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w57],[w102,w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 50) (nx := s26_x_6) (decHints s26_P 598 [554338240732101380,7384631694084963195,306320071472872315,4323530409842312206,12767143162141738092,9261653601603559358,1007870271033216012,4764250017347212837,1085697162127413472,1225296724918014013,217067798003850768,9228207487668195598,1324306101757354368,162695020876533266,2457595070503825890,1319853831782203921,1953747560610729490,12889736928299782159,1781373869799184152,8778332712304425142,13740774746111166365,17811262773390728479,16208590005713221392,1297583018462813967,2315165773206959630,3323424601095087169,2391994386785763633,3616920594552009233,3319769909254304306,3599701383647054901,6854203017637810517,5777925188869178704,1246249474466910222,1490985135138083147,17945596264864411979,6129692755901938129,14628620725375776017,14672912358600058928,4376573790913998010,3460035756229320752,17424576501257531396,12335624713658158096,9225624184360474143,1070558947760244829,8211242859876299279,9318780246944612849,12950154445711083613,12950104841875469245,4035366966494344125,14677248230191267888,8797661693149]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 8 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 8) (nx := s26_x_7) (decHints s26_P 42 [5416787105323074244,14173607273102592812,1101209591813377858,14969604986437766986,37716002244]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T := 16782920098433788136
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,64,128]
def s27_QM : List Nat := [1,2,4,16]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T := 247138800590783342
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (255,4,[0,1,2],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(5,[]),(0,[(2,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,256,512]
def s28_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[4,5,6,0,1,2,3,10,7,8,9,12,13,11,14,15]]
def s28_d_4 : List (List Nat) := [[w8,w0,w126,w11,w23],[w30,w8,w0,w11,w23]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [67]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 2 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w3,w11,w18],[w127,w0,w3,w11],[w8,w0,w3,w11,w23],[w128,w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 2) (nx := s28_x_4) (decHints s28_P 72 [1541749627267602021,11060858681288562262,1010777371815607816,2383090511595651252,506420822353851392,0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 4 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 4) (nx := s28_x_5) (decHints s28_P 26 [122172304367292946,14693893588140852]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T := 161569101980762686
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (255,4,[0,1,2],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(255,4,[0,1,2],false),(3855,3,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,512]
def s29_QM : List Nat := [1,64,128,256,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,3,2,1,5,4]]
def s29_d_3 : List (List Nat) := [[w28,w8,w0,w3]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w8,w0,w3,w19,w11]]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 5 [266800]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w8,w0,w3,w11]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 17 [2676302424886489568,188705]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T := 7634982975250426
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3342387,5,[0,2,4],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (808464432,4,[0,3,4],true) := mkSlice (w := 4) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (84215045,4,[3,1,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1431655765,7,[2,3,1,4],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(3342387,5,[0,2,4],false),(13107,5,[0,2,3],false),(808464432,4,[0,3,4],true),(1347440720,4,[1,3,4],true),(84215045,4,[3,1,4],false),(1431655765,7,[2,3,1,4],false),(202116108,3,[0,3,4],false),(16711680,3,[2,1,0],true),(3435973836,6,[0,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,1,2)]),(0,[(0,1,2)]),(2,[]),(3,[]),(0,[(2,1,2)]),(4,[]),(0,[(1,1,2)]),(1,[(3,2,1)]),(1,[(1,1,2)]),(5,[(1,1,3),(3,2,4)]),(6,[]),(7,[]),(8,[]),(5,[(1,1,3)]),(5,[]),(1,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,16,17,19,20],[0,2,13,14,15,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,65536,131072,524288,1048576]
def s30_QM : List Nat := [1,4,8192,16384,32768,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 17 17 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,3,1,4,6,5,10,12,14,13,15,7,17,2,11,20],[16,18,19,21,8,9,22,23,24,25]]
def s30_d_5 : List (List Nat) := [[w82,w109,w8,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w74,w8,w0,w11,w33,w47],[w76,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w77],[w45,w8,w0,w11,w47,w73],[w79,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w80,w47],[w109,w8,w3,w11,w47,w57],[w8,w0,w81,w3,w11,w47,w57],[w82,w8,w0,w3,w11,w47,w57]]
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 1) (nx := s30_x_5) (decHints s30_P 152 [3612257647846404608,1226474571931127838,302924547271766803,49735317632102411,16226823642216157441,153123556068249600,836281066867474449,144754349275562836,16577194288069585733,9043346156385201,31836508238527275]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 9 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w8,w0,w3,w11,w33,w47],[w45,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w73],[w74,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w57]]
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 9) (nx := s30_x_6) (decHints s30_P 268 [16226783925812200192,2167040731919691314,7714123079715127579,2594528596901245729,1238736463043905460,4674768162737298947,1234321794439333041,3320017361123352083,1157475824058835235,2387271870124527649,1156879823968395793,10665143072636092811,379634153515254340,3693255383583039713,2676581979733108020,2387209211568919838,16178766106196977010,18305025170083047201,8420367299382987524,1009369420568376433]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 5 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w8,w0,w3,w11,w47]]
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 5) (nx := s30_x_7) (decHints s30_P 39 [12108104244429626000,12803892701121515688,6559686763420015366]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def stop_T := 94861440859592698
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,0,16),(5,10,42)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3342387,4,[2,0,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348813882916864,7,[0,4,2,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,2,1,3,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (52428,4,[2,0,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (16557098926080,3,[0,3,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,4,5,0,3],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18764712120593,4,[2,3,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (361700864190383365,4,[3,4,5,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4919056694140731392,3,[2,3,5],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (252645135,7,[3,1,4,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1080880403494997760,4,[0,1,5,4],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,5,4],true) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14355442855575552,4,[2,0,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (93823560581120,4,[2,1,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6148820867675914240,5,[5,3,1,2],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (13245679143948,4,[0,5,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,5,1,0,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (57421771422302208,3,[2,0,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820866244280320,3,[3,1,2],true) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374687579166474495,7,[2,1,5,0,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (13107,5,[0,2,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17361393124654452495,8,[1,5,3,0,2],false) := mkEqSlice (src := 2) (dst := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3674993371882992384,4,[0,2,5,4],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17298308644996116495,8,[1,4,5,0,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4294967295,9,[2,1,3,4,0],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1229782937960972288,4,[4,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18446462598732906495,9,[2,1,3,0,4],false) := mkEqSlice (src := 4) (dst := 5) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (858993459,7,[2,3,4,0],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,3,5,4],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12297829381041378645,9,[2,1,3,4,0],false) := mkEqSlice (src := 0) (dst := 5) stop_B s26_B s26_L (by decide +kernel)
def stop_Z : List SliceD := [(3342387,4,[2,0,4],false),(3689348813882916864,7,[0,4,2,3],false),(217020518463700992,4,[3,0,4],false),(983055,4,[0,1,4],false),(6148914691236517205,7,[4,2,1,3,5],false),(52428,4,[2,0,3],false),(16557098926080,3,[0,3,1],false),(14757395258967641292,7,[2,4,5,0,3],false),(18764712120593,4,[2,3,5],false),(361700864190383365,4,[3,4,5,1],false),(4919056694140731392,3,[2,3,5],false),(252645135,7,[3,1,4,0],false),(1080880403494997760,4,[0,1,5,4],true),(4222189075169280,4,[0,1,4],false),(13889313184910721216,4,[0,3,5,4],true),(14355442855575552,4,[2,0,4],false),(93823560581120,4,[2,1,3],false),(6148820867675914240,5,[5,3,1,2],true),(13245679143948,4,[0,5,3],false),(1085102592571150095,8,[3,5,1,0,4],false),(57421771422302208,3,[2,0,4],false),(6148820866244280320,3,[3,1,2],true),(18374687579166474495,7,[2,1,5,0,3],false),(13107,5,[0,2,3],false),(17361393124654452495,8,[1,5,3,0,2],false),(3674993371882992384,4,[0,2,5,4],true),(17298308644996116495,8,[1,4,5,0,2],false),(4294967295,9,[2,1,3,4,0],false),(1229782937960972288,4,[4,2,3],false),(18446462598732906495,9,[2,1,3,0,4],false),(858993459,7,[2,3,4,0],false),(3472328296227680304,4,[0,3,5,4],true),(12297829381041378645,9,[2,1,3,4,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0)]),(1,[(1,2,3),(3,0,4),(1,5,1)]),(2,[]),(2,[(3,1,0)]),(3,[]),(2,[(1,1,0)]),(4,[(1,2,1),(1,1,3),(0,3,4)]),(3,[(3,0,1)]),(5,[]),(5,[(2,0,2)]),(6,[]),(5,[(1,1,0)]),(7,[(2,3,1),(1,0,4),(3,3,6)]),(8,[]),(2,[(1,2,0)]),(9,[]),(1,[(1,0,2),(1,0,3)]),(10,[]),(11,[(1,3,0)]),(11,[(1,3,0),(2,3,0)]),(12,[]),(11,[(3,0,3)]),(13,[]),(4,[(1,2,1),(1,1,3)]),(4,[(1,2,1),(0,3,4)]),(4,[(3,1,3),(0,3,4)]),(4,[(1,1,3),(0,3,4)]),(1,[(1,0,2),(1,4,3)]),(11,[(3,3,1),(1,4,2)]),(14,[]),(11,[(1,3,0),(2,1,0)]),(4,[(1,2,1),(2,3,4)]),(7,[(1,3,0),(2,5,4)]),(15,[(1,1,0)]),(16,[(1,1,0)]),(11,[(1,0,2),(3,3,4)]),(11,[(1,0,2),(0,1,4)]),(7,[(1,3,0),(2,4,2)]),(1,[(1,0,2)]),(11,[(3,1,2),(1,4,0),(2,3,2)]),(11,[(0,3,2),(1,4,0)]),(11,[(2,3,0),(3,4,1)]),(1,[(1,0,2),(2,4,3)]),(7,[(2,4,2),(1,5,3)]),(17,[(2,1,0)]),(0,[]),(1,[(1,0,3),(3,0,1)]),(16,[]),(17,[(0,1,0)]),(7,[(2,4,2),(3,3,5)]),(18,[]),(19,[(1,3,0),(2,5,4)]),(20,[]),(11,[(1,3,0),(2,4,2)]),(11,[(2,3,0),(1,1,4)]),(11,[(2,3,0),(1,4,2)]),(21,[]),(22,[(1,1,0)]),(3,[(0,1,2)]),(1,[(3,2,1),(1,4,3)]),(11,[(0,3,2),(1,4,1),(1,0,2)]),(23,[]),(11,[(0,3,2),(1,0,2)]),(24,[(1,0,4),(1,4,2)]),(5,[(1,0,2)]),(23,[(2,1,2)]),(23,[(3,1,2)]),(18,[(2,2,1)]),(11,[(1,3,2)]),(11,[(2,3,2),(2,4,0)]),(11,[(2,3,2),(1,0,2)]),(23,[(1,0,1)]),(7,[(2,3,1),(1,5,4)]),(7,[(2,3,1),(1,0,4)]),(7,[(2,3,1),(2,4,2)]),(1,[(2,0,1)]),(19,[(2,3,4),(2,0,1),(1,6,5)]),(7,[(2,3,1),(2,4,2),(1,6,5)]),(1,[(2,0,1),(1,3,1)]),(11,[(2,3,2),(1,0,2),(3,3,5)]),(16,[(3,1,2)]),(17,[(2,2,3)]),(11,[(2,3,2),(1,0,2),(3,1,5)]),(19,[(1,3,1),(1,0,4),(3,2,6)]),(13,[(3,1,2)]),(19,[(1,0,4),(2,0,1),(1,6,3)]),(7,[(1,0,4),(3,3,5)]),(0,[(1,2,0)]),(18,[(3,0,1)]),(1,[(1,3,1),(3,0,4)]),(4,[(1,1,3)]),(7,[(1,0,4)]),(4,[(3,1,3)]),(17,[]),(25,[]),(26,[(1,3,4)]),(4,[(1,2,1)]),(7,[(1,3,2)]),(4,[(0,3,4)]),(7,[(1,3,0)]),(11,[(0,1,3)]),(11,[(3,3,1)]),(11,[(2,3,2)]),(11,[(2,1,0)]),(11,[(1,0,2)]),(26,[(2,3,4)]),(22,[]),(7,[(2,4,2)]),(24,[(2,3,4)]),(11,[(1,0,2),(3,1,4)]),(11,[(1,0,2),(0,3,4)]),(1,[(2,0,2)]),(23,[(1,0,2)]),(1,[(1,0,3)]),(7,[(1,3,4)]),(11,[(1,3,0),(0,1,4)]),(1,[(1,0,3),(2,4,1)]),(11,[(1,3,0),(0,4,2)]),(1,[(1,3,1)]),(27,[(1,4,3),(3,2,5)]),(28,[]),(27,[(2,4,2),(1,5,0),(1,1,6)]),(27,[(2,4,2),(1,5,0),(2,1,6)]),(29,[(3,3,2),(1,5,4)]),(27,[(3,4,2),(1,5,3)]),(27,[(0,4,3),(1,5,1),(1,0,2)]),(7,[(1,4,1)]),(24,[(1,4,2)]),(27,[(0,4,3),(1,5,0),(1,0,2)]),(27,[(0,4,3),(1,5,0),(1,6,2)]),(1,[(1,0,1)]),(26,[(1,3,1)]),(27,[(1,4,3),(1,1,0),(3,2,5)]),(27,[(2,4,3),(1,5,2),(1,1,0)]),(26,[(2,3,1)]),(7,[(2,3,1)]),(27,[(2,4,3),(1,0,3),(3,2,6)]),(27,[(2,4,3),(1,2,3),(3,1,6)]),(27,[(3,4,3),(0,2,4)]),(1,[(3,0,1)]),(1,[(1,2,3)]),(4,[(1,1,3),(0,5,4)]),(1,[(1,3,1),(3,2,4)]),(1,[(1,2,3),(3,0,4)]),(27,[(1,1,0),(2,5,2),(1,6,4)]),(30,[(1,0,1)]),(19,[(2,2,1),(1,5,3)]),(23,[(3,1,2),(1,3,0)]),(1,[(1,1,2),(1,4,3)]),(27,[(3,1,3),(1,5,0),(1,6,2)]),(1,[(1,1,2),(1,3,1)]),(27,[(1,0,3),(3,2,5)]),(27,[(1,0,3),(3,2,5),(1,6,4)]),(22,[(3,1,4)]),(27,[(1,4,1),(1,4,0)]),(27,[(1,4,1),(1,4,2)]),(7,[]),(27,[(1,4,1),(2,5,0)]),(27,[(1,4,1),(2,5,2)]),(4,[]),(27,[(2,4,1),(1,5,0)]),(27,[(2,4,1),(1,5,2)]),(26,[(3,3,1)]),(19,[(1,3,1)]),(27,[(1,4,0),(1,1,0)]),(1,[]),(27,[(1,4,0),(1,1,5)]),(31,[]),(27,[(1,4,0),(3,1,5)]),(27,[(1,4,0),(1,1,2)]),(27,[(1,4,0),(3,0,2)]),(27,[(1,4,0),(1,0,3)]),(19,[(2,0,1)]),(27,[(2,4,0),(1,1,2)]),(27,[(0,4,2),(1,5,3)]),(27,[]),(27,[(1,4,2),(1,4,3)]),(27,[(1,4,2)]),(27,[(1,4,2),(1,1,5)]),(27,[(1,4,2),(3,1,5)]),(1,[(1,2,1)]),(27,[(1,4,2),(1,2,3)]),(27,[(1,4,2),(2,2,3)]),(32,[(1,4,2)]),(27,[(1,4,2),(1,5,3)]),(27,[(1,4,2),(2,5,3)]),(27,[(2,4,2),(1,5,1)]),(27,[(2,4,2),(1,5,0)]),(27,[(2,4,2),(1,5,3)]),(27,[(3,4,2),(1,4,3)]),(27,[(3,4,2),(3,4,3)]),(27,[(3,4,2),(1,2,3)]),(26,[(0,3,1)]),(27,[(0,4,3),(1,0,2)]),(27,[(2,4,3),(1,5,2)]),(27,[(2,4,3),(1,2,3)]),(27,[(3,4,3),(1,0,2)]),(27,[(0,4,2)]),(26,[]),(27,[(1,1,0),(1,0,2)]),(19,[(2,2,1)]),(1,[(3,0,3)]),(1,[(3,2,3)]),(27,[(3,1,2),(1,5,4)]),(23,[(1,1,2)]),(27,[(1,0,3),(3,4,5)]),(27,[(1,2,3),(3,4,5)]),(27,[(1,2,3),(3,1,5)]),(27,[(2,2,3),(1,5,4)]),(27,[(1,2,3)]),(27,[(1,4,1)]),(27,[(2,4,1)]),(27,[(1,4,0)]),(19,[]),(27,[(2,4,0)]),(27,[(2,2,4)]),(27,[(2,4,2)]),(27,[(1,4,3)]),(27,[(2,4,3)]),(27,[(1,1,0)]),(27,[(2,1,0)]),(27,[(1,1,2)]),(27,[(3,1,2)]),(27,[(1,0,2)]),(27,[(3,0,2)]),(27,[(1,0,3)]),(27,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,14,16,20,22,24,26,28,30,33,35,36,37,38,39,40,41,48,52,54,56],[0,2,11,13,15,17,18,19,21,23,25,27,29,31,32,34,42,43,44,45,46,47,49,50,51,53,55,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,16,32,64,128,256,512,1024,4096,16384,65536,1048576,4194304,16777216,67108864,268435456,1073741824,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,281474976710656,4503599627370496,18014398509481984,72057594037927936]
def stop_QM : List Nat := [1,4,2048,8192,32768,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648,4294967296,17179869184,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 227 227 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,13,2,8,0,20,17,93,18,10,47,29,50,22,15,61],[45,38,44,34,11,1,159,31,52,5,21,165,156,96,16,23],[113,68,3,92,104,102,213,90,94,48,118,140,14,56,70,24],[91,99,35,81,114,40,107,27,95,175,172,42,75,32,66,112],[53,84,71,135,7,97,120,126,227,51,64,36,43,163,198,180],[237,72,98,228,230,73,234,240,244,247,248,249,256,262,46,229],[233,242,28,245,246,255,261,287,124,231,232,236,243,33,252,258],[265,273,274,69,86,106,145,177,235,238,250,253,254,37,269,275],[55,290,296,298,101,320,399,9,241,251,259,263,264,268,272,54],[276,281,282,283,284,285,286,289,292,293,295,297,301,303,311,313],[103,397,398,130,131,469,503,25,257,260,267,270,278,280,67,299],[300,302,304,306,308,312,239,271,291,315,319,334,335,109,349,361],[378,381,396,400,412,428,436,456,472,479,134,490,491,525,279,62],[288,74,78,305,310,277,294,317,324,329,330,331,332,350,352,353],[356,370,376,377,391,395,401,402,404,417,418,419,420,421,424,426],[427,430,435,438,442,443,444,445,446,447,448,449,454,455,460,461],[463,465,466,474,477,478,480,481,496,508,143]]
def stop_d_4 : List (List Nat) := [[w129,w19,w130,w21,w47],[w131,w8,w19,w21,w47],[w131,w8,w19,w18,w47],[w8,w19,w11,w132,w133]]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [2740]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w6,w134,w19,w11,w18,w47],[w135,w22,w8,w19,w18,w47],[w64,w136,w6,w19,w11,w133],[w129,w19,w11,w21,w47,w137],[w22,w129,w19,w11,w47,w137],[w129,w6,w19,w130,w11,w47],[w58,w129,w0,w6,w130,w47],[w129,w0,w3,w130,w21,w47],[w8,w6,w19,w130,w21,w47],[w8,w134,w19,w11,w21,w47],[w8,w19,w130,w21,w47],[w22,w8,w134,w19,w11,w47],[w25,w8,w0,w6,w130,w47],[w25,w8,w0,w130,w21,w47],[w131,w8,w0,w3,w21,w47],[w8,w19,w11,w21,w138,w133],[w22,w8,w19,w11,w138,w133],[w8,w136,w19,w11,w21,w133],[w22,w8,w136,w19,w11,w133],[w8,w139,w21,w47,w133],[w8,w140,w19,w11,w21,w47],[w8,w141,w19,w11,w21,w47],[w8,w139,w11,w47,w111,w133],[w22,w8,w19,w11,w142,w133],[w22,w143,w8,w19,w11,w133],[w8,w139,w11,w47,w144,w133],[w22,w8,w145,w19,w11,w47],[w22,w146,w8,w19,w11,w47],[w22,w8,w140,w19,w11,w47],[w22,w8,w147,w19,w11,w47],[w22,w8,w141,w19,w11,w47],[w148,w149,w6,w19,w11,w133],[w8,w6,w19,w11,w150,w47],[w6,w19,w11,w150,w47],[w151,w148,w6,w19,w11,w47],[w8,w0,w152,w153,w11,w133],[w129,w3,w19,w130,w18,w47],[w25,w129,w0,w3,w130,w47],[w8,w19,w130,w18,w21,w47],[w131,w8,w0,w3,w18,w47],[w154,w8,w19,w18,w47,w133],[w8,w19,w18,w21,w155,w133],[w8,w19,w11,w156,w21,w47],[w8,w19,w18,w157,w47,w133],[w158,w8,w19,w11,w47,w133],[w8,w159,w19,w11,w21,w47],[w151,w8,w160,w19,w11,w47],[w161,w8,w160,w19,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 55 [66146683162444002,585202629164269791,5672582231486048287,306282434041932606,12983669852797546160,783425550]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w8,w162,w141,w19,w11,w47],[w8,w162,w163,w164,w11,w47],[w165,w22,w8,w163,w11,w47],[w8,w162,w166,w163,w11,w47],[w8,w61,w19,w11,w138,w133],[w8,w136,w61,w19,w11,w133],[w8,w167,w3,w19,w11,w133],[w151,w8,w168,w19,w11,w57],[w151,w8,w169,w11,w170,w47],[w151,w8,w168,w169,w11,w57],[w171,w8,w19,w11,w33,w47],[w172,w8,w19,w11,w33,w47],[w8,w19,w130,w33,w47,w53],[w135,w173,w8,w19,w11,w47],[w151,w8,w174,w19,w11,w57],[w8,w174,w141,w19,w11,w47],[w175,w8,w0,w174,w11,w133],[w176,w8,w19,w11,w33,w47],[w177,w178,w19,w11,w33,w133],[w177,w8,w19,w55,w33,w133],[w179,w8,w19,w11,w33,w47],[w180,w8,w0,w152,w11,w133],[w177,w181,w0,w3,w11,w133],[w177,w58,w8,w182,w11,w133],[w151,w177,w8,w3,w182,w11],[w129,w8,w19,w130,w33,w47],[w129,w63,w0,w3,w130,w47],[w183,w8,w3,w11,w184,w47],[w31,w8,w19,w11,w138,w133],[w8,w19,w11,w185,w138,w133],[w8,w19,w11,w186,w138,w133],[w187,w188,w8,w19,w11,w133],[w8,w19,w11,w189,w138,w133],[w31,w8,w136,w19,w11,w133],[w31,w19,w190,w11,w47,w133],[w8,w19,w11,w150,w191,w47],[w148,w147,w3,w19,w11,w47],[w147,w192,w0,w3,w11,w47],[w8,w147,w3,w182,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 18 [1004348555273761660,560639543714058176]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 87 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w19,w11,w18,w47,w137],[w25,w0,w6,w11,w18,w47,w137],[w26,w6,w19,w11,w18,w47,w133],[w22,w8,w19,w18,w47,w133],[w8,w6,w193,w19,w18,w47,w133],[w28,w8,w6,w19,w18,w47,w133],[w135,w8,w6,w19,w11,w18,w47],[w151,w8,w6,w19,w11,w18,w47],[w161,w8,w6,w19,w11,w18,w47],[w161,w25,w8,w0,w6,w11,w47],[w151,w25,w8,w0,w6,w11,w47],[w8,w6,w19,w11,w194,w133],[w8,w195,w6,w19,w11,w133],[w64,w129,w6,w19,w11,w47,w133],[w22,w64,w8,w0,w19,w47,w133],[w26,w64,w6,w19,w11,w47,w133],[w22,w64,w8,w19,w47,w133],[w28,w64,w8,w6,w19,w47,w133],[w8,w19,w11,w21,w47,w53,w133],[w22,w8,w19,w11,w47,w53,w133],[w129,w6,w19,w11,w47,w137],[w58,w129,w0,w6,w11,w47,w137],[w129,w0,w3,w11,w21,w47,w137],[w22,w129,w0,w3,w11,w47,w137],[w129,w0,w3,w6,w130,w11,w47],[w129,w8,w19,w11,w21,w47,w133],[w22,w129,w8,w19,w11,w47,w133],[w8,w6,w19,w11,w21,w47,w137],[w8,w19,w11,w21,w47,w137],[w22,w8,w19,w11,w47,w137],[w8,w6,w134,w19,w11,w47],[w8,w6,w19,w130,w11,w47],[w58,w8,w0,w6,w130,w47],[w8,w0,w3,w6,w130,w21,w47],[w25,w8,w0,w11,w21,w47,w137],[w8,w0,w3,w130,w21,w47],[w8,w6,w19,w11,w138,w133],[w8,w136,w6,w19,w11,w133],[w26,w8,w19,w11,w21,w47,w133],[w22,w26,w8,w19,w11,w47,w133],[w26,w60,w6,w19,w11,w47,w133],[w22,w26,w6,w19,w11,w47,w133],[w22,w8,w19,w21,w47,w133],[w8,w149,w19,w11,w21,w47,w133],[w196,w8,w19,w11,w21,w47,w133],[w151,w8,w6,w19,w11,w21,w47],[w8,w193,w19,w21,w47,w133],[w28,w8,w19,w21,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 421 [14776067299083434811,4362180167935090963,12870050985027862536,12947914810187311875,17879062981677133827,13742175430745862413,182430536089648825,6918843117177275899,436292836976255022,5309914426581301680,2607473792314355936,8936188132095386267,266240397003146299,65691294721622704,17508195706738807289,7719048747706048745,18095273083759636243,11492042666604945,4587812041939033932,3099918188120617648,268029202353152520,12354044168179259,13173293765137424610,1021823451639720377,346786002266104416,17353477689950817550,8017570749976019025,12343363634775479036,926368924938800159,3264841582221722911,7007428337373453086,2173472470989992481,11212592984864473841,2493631004530583986,16945652451366937243,17450050179468239906,12948903019346566032,4268005326256640766,13025871433181630687,16933793017678050575,1058359017536880816,16935732242241224939,1060012683454976223]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w8,w197,w19,w11,w21,w47,w133],[w198,w8,w19,w11,w21,w47,w133],[w135,w8,w19,w11,w21,w47],[w151,w8,w19,w11,w21,w47],[w8,w19,w11,w199,w21,w47,w133],[w200,w8,w19,w11,w21,w47,w133],[w201,w8,w19,w11,w21,w47],[w8,w6,w139,w11,w47,w133],[w22,w8,w19,w11,w47,w111,w133],[w22,w202,w8,w19,w11,w47,w133],[w135,w22,w8,w6,w19,w11,w47],[w151,w22,w8,w6,w19,w11,w47],[w22,w8,w163,w11,w47,w133],[w22,w8,w139,w19,w11,w47,w133],[w22,w8,w139,w11,w47,w133],[w22,w8,w19,w11,w47,w144,w133],[w22,w8,w19,w11,w203,w47,w133],[w22,w8,w19,w11,w47,w204],[w22,w8,w197,w19,w11,w47,w133],[w198,w22,w8,w19,w11,w47,w133],[w135,w22,w8,w19,w11,w47],[w151,w22,w8,w19,w11,w47],[w8,w6,w19,w11,w205,w133],[w8,w6,w206,w19,w11,w133],[w207,w8,w6,w11,w47,w133],[w8,w6,w19,w11,w208,w47,w133],[w8,w149,w6,w19,w11,w57,w133],[w209,w8,w6,w19,w11,w47,w133],[w151,w8,w6,w19,w11,w47,w111],[w8,w6,w19,w11,w210,w47,w133],[w196,w102,w8,w6,w19,w11,w133],[w151,w196,w8,w6,w19,w11,w47],[w8,w6,w19,w11,w211,w47,w133],[w8,w6,w19,w212,w11,w47,w133],[w213,w8,w19,w11,w47,w133],[w8,w6,w19,w11,w155,w133],[w214,w8,w6,w19,w11,w133],[w8,w215,w6,w19,w11,w47,w133],[w8,w140,w6,w19,w11,w47],[w8,w6,w19,w164,w11,w47],[w8,w19,w11,w216,w47,w133],[w217,w8,w19,w11,w47,w133],[w148,w6,w19,w11,w47,w133],[w8,w6,w218,w11,w47,w133],[w151,w8,w6,w19,w11,w47,w57],[w8,w219,w19,w11,w47,w133],[w8,w220,w19,w11,w47,w133],[w8,w147,w6,w19,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 401 [50298122221515499,17296087544453054128,301372705415946481,12892657009810387077,17598675646646723930,12695434335020336274,12947942161704459049,2373976713535403075,12746593492536083541,10589153785794412354,5639549325029913407,23558390530581311,1509269009888972347,2373645622146903851,17892849156755235391,6072275203406102546,315267783158943824,11169379641381488142,3006630909989031428,699821498926381825,10059704913597535490,16157583108820966944,153157825680056352,5053080977293861346,146844184561983492,162727866944062178,2173602417636017634,16293465037600657231,1018341947156205571,16581728126581608452,16335391283604616529,11177968489469453921,64739403328335819,13131126523541119042,16168169245914446595,17879853531414937121,18]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w8,w6,w141,w19,w11,w47],[w8,w0,w152,w6,w11,w57,w133],[w8,w221,w0,w3,w11,w57,w133],[w196,w8,w0,w3,w11,w222,w133],[w223,w8,w0,w3,w11,w47,w133],[w224,w8,w0,w3,w153,w11,w133],[w151,w22,w58,w8,w0,w6,w47],[w8,w0,w6,w11,w225,w47,w133],[w58,w148,w0,w6,w11,w47,w133],[w58,w8,w147,w0,w6,w11,w47],[w8,w0,w6,w11,w208,w73,w133],[w226,w8,w0,w3,w11,w47,w133],[w227,w8,w0,w3,w11,w47,w133],[w151,w8,w228,w3,w6,w11,w47],[w8,w228,w162,w11,w47,w133],[w8,w228,w3,w11,w47,w204],[w8,w229,w3,w11,w47,w144,w133],[w22,w8,w230,w11,w47,w133],[w22,w8,w147,w0,w3,w11,w47],[w8,w3,w6,w231,w11,w57,w133],[w209,w8,w0,w3,w149,w11,w133],[w148,w0,w3,w149,w6,w11,w133],[w151,w148,w0,w3,w6,w11,w47],[w151,w109,w8,w3,w6,w11,w47],[w151,w82,w8,w0,w6,w11,w47],[w151,w8,w0,w3,w153,w11,w47],[w151,w232,w8,w0,w3,w11,w47],[w129,w3,w19,w11,w18,w47,w137],[w25,w129,w0,w3,w11,w47,w137],[w129,w0,w3,w130,w11,w18,w47],[w129,w0,w3,w130,w18,w47],[w8,w19,w11,w18,w21,w47,w137],[w8,w3,w134,w19,w11,w18,w47],[w8,w3,w19,w130,w18,w47],[w8,w0,w3,w130,w18,w21,w47],[w25,w8,w0,w3,w130,w18,w47],[w25,w8,w0,w3,w130,w47],[w8,w3,w19,w11,w18,w138,w133],[w8,w136,w3,w19,w11,w18,w133],[w49,w8,w19,w11,w33,w47,w133],[w8,w193,w19,w18,w21,w47,w133],[w8,w233,w19,w11,w21,w47,w133],[w135,w8,w19,w11,w18,w21,w47],[w96,w8,w19,w18,w21,w47,w133],[w8,w19,w11,w234,w21,w47,w133],[w49,w8,w19,w11,w21,w47,w133],[w161,w8,w19,w11,w21,w47],[w8,w3,w19,w18,w155,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 221 [17477131123428584226,1307433812311764977,17442235138480415475,1419685791736312098,4916538962528679252,5768990236308911419,7002829904529335333,6175085431780172863,6886549477208160179,17641954650997481264,12157662218652167941,17352633806803415276,5558544832176194051,4543573197331943648,6048557563516047861,2252013093202674160,16147089592886955532,3688081759644312305,16937674423390896210,2234716890153550256,3100902132048494376,7303346472069497695,18352184658000407392,1058604360754180133]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w8,w140,w3,w19,w11,w18,w47],[w8,w3,w19,w11,w156,w18,w47],[w8,w3,w218,w18,w47,w133],[w8,w3,w141,w19,w11,w18,w47],[w151,w49,w8,w3,w19,w11,w47],[w8,w19,w11,w18,w235,w47,w133],[w8,w160,w19,w11,w18,w47,w133],[w161,w49,w8,w3,w19,w11,w47],[w8,w160,w19,w11,w47,w133],[w8,w3,w159,w19,w11,w18,w47],[w8,w0,w3,w152,w18,w57,w133],[w49,w8,w0,w3,w152,w11,w133],[w8,w0,w3,w18,w157,w47,w133],[w158,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w236],[w151,w8,w0,w3,w160,w11,w47],[w237,w8,w0,w3,w11,w133],[w161,w238,w8,w3,w11,w47],[w161,w8,w0,w3,w160,w11,w47],[w135,w8,w162,w19,w11,w47],[w151,w8,w162,w19,w11,w47],[w8,w163,w11,w21,w47,w133],[w8,w162,w193,w163,w11,w47,w133],[w165,w8,w162,w163,w11,w47],[w151,w8,w162,w163,w11,w47],[w8,w19,w11,w33,w47,w239,w133],[w8,w240,w11,w33,w47,w133],[w127,w8,w3,w141,w19,w11,w47],[w8,w61,w19,w11,w47,w53,w133],[w129,w8,w61,w19,w11,w47,w133],[w26,w8,w0,w61,w11,w47,w133],[w26,w8,w61,w19,w11,w47,w133],[w28,w8,w61,w19,w47,w133],[w8,w61,w197,w19,w11,w47,w133],[w198,w8,w61,w19,w11,w47,w133],[w8,w147,w0,w3,w11,w194],[w8,w0,w3,w152,w11,w194,w133],[w28,w8,w0,w3,w194,w133],[w28,w8,w3,w19,w194,w133],[w8,w0,w3,w241,w11,w194,w133],[w8,w242,w0,w3,w11],[w64,w147,w0,w3,w47,w57],[w64,w8,w0,w3,w47,w243],[w64,w8,w3,w19,w11,w138,w133],[w64,w8,w136,w3,w19,w11,w133],[w64,w8,w3,w218,w47,w133],[w64,w8,w0,w3,w152,w57,w133],[w183,w64,w8,w3,w55,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 342 [16961166653043896352,15846853098056103292,2329033853172330271,8356217250568485779,1104198001148452866,12892400709233501173,4014886565003092845,17676999160424056147,522271851438897937,18125493946273620070,4922682883500531915,811018145228999680,1588428241624578827,13069317925505643615,10073368333882100585,6144137726432639157,2958628626101130575,10444455706985303934,17592201103413495026,9001339391062474553,5167794690753036412,433102047018465204,27127335570048542,6577942162357749254,330368334721582219,208291757715096606,57292783499665472,554017523028941691,204269158652164016,1004925449349493774,13077401025968075667,16114739243965943294,7198940767340448304,11734515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w8,w244,w3,w11,w33,w57,w133],[w151,w8,w244,w3,w11,w33,w47],[w151,w8,w244,w3,w11,w57],[w8,w19,w11,w170,w47,w133],[w8,w168,w19,w11,w57,w133],[w151,w8,w168,w19,w11,w47],[w151,w8,w0,w168,w11,w33,w47],[w58,w8,w0,w168,w11,w57,w133],[w151,w58,w8,w0,w168,w11,w47],[w151,w8,w0,w3,w168,w11,w57],[w8,w169,w11,w170,w47,w133],[w8,w168,w169,w11,w57,w133],[w151,w8,w168,w169,w11,w47],[w151,w8,w0,w168,w11,w170,w47],[w245,w8,w0,w168,w11,w57,w133],[w151,w245,w8,w0,w168,w11,w47],[w151,w8,w0,w168,w11,w57],[w8,w19,w246,w33,w47,w133],[w151,w8,w3,w19,w246,w47],[w151,w8,w0,w3,w246,w73],[w8,w19,w246,w170,w47,w133],[w247,w8,w3,w19,w246,w47],[w247,w8,w0,w3,w246,w73],[w248,w8,w11,w33,w47,w133],[w249,w8,w19,w11,w33,w57,w133],[w151,w249,w8,w19,w11,w33,w47],[w249,w8,w19,w11,w33,w75,w133],[w250,w249,w8,w19,w11,w33,w47],[w151,w249,w8,w3,w19,w11,w57],[w171,w8,w3,w19,w11,w47],[w82,w249,w8,w0,w11,w33,w133],[w171,w8,w0,w3,w11,w33,w47],[w172,w8,w0,w3,w11,w33,w47],[w58,w171,w8,w0,w3,w11,w47],[w171,w8,w0,w3,w11,w73],[w151,w109,w249,w8,w3,w11],[w151,w82,w249,w8,w0,w3,w11],[w8,w19,w11,w33,w47,w53,w137],[w8,w3,w19,w130,w11,w47,w53],[w8,w0,w3,w130,w33,w47,w53],[w8,w0,w3,w11,w251,w47,w53],[w58,w8,w0,w3,w130,w47,w53],[w31,w8,w19,w11,w47,w53,w133],[w8,w193,w19,w33,w47,w53,w133],[w28,w8,w19,w33,w47,w53,w133],[w135,w8,w19,w11,w33,w47,w53],[w151,w8,w19,w11,w33,w47,w53],[w250,w8,w19,w11,w33,w47,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 315 [15835516083167616987,13023767697033493371,5815489347809023927,1036361848775707458,14655687302746157363,10757182933130162409,8877896227143628639,12818592118582239027,1007052529729605808,16576355523604978675,16384994566532444466,4115780890161026547,1005312040760482251,8897766731000864532,8897788596278768355,12804035148077413273,14636226844880386769,16400231438049226985,2175495335366793136,12473593354131662021,16361186784158961435,16824056473452125361,5502873053779440432,12894072849830298188,13569110791041429517,804842037743781165,2466017352189235282,11958070532809695897,6863668282351739801,13237173381586161307,3404219611141316151,1812668652]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w8,w3,w141,w19,w11,w47,w53],[w8,w0,w174,w193,w11,w47,w133],[w8,w19,w11,w252,w47,w133],[w173,w8,w19,w11,w47,w133],[w8,w174,w193,w19,w11,w47,w133],[w28,w8,w174,w19,w11,w47,w133],[w135,w8,w174,w19,w11,w47],[w8,w174,w19,w11,w57,w133],[w102,w8,w174,w19,w11,w133],[w151,w8,w174,w19,w11,w47],[w58,w8,w0,w174,w11,w57,w133],[w102,w58,w8,w0,w174,w11,w133],[w151,w58,w8,w0,w174,w11,w47],[w151,w8,w0,w3,w174,w11,w57],[w8,w0,w3,w193,w253,w47,w133],[w8,w3,w193,w19,w253,w47,w133],[w135,w8,w3,w19,w11,w253,w47],[w8,w0,w3,w152,w11,w253,w133],[w8,w0,w3,w254,w11,w47,w133],[w177,w8,w193,w19,w33,w47,w133],[w177,w28,w8,w19,w33,w47,w133],[w135,w177,w8,w19,w11,w33,w47],[w177,w8,w19,w11,w33,w57,w133],[w177,w102,w8,w19,w11,w33,w133],[w151,w177,w8,w19,w11,w33,w47],[w177,w8,w19,w11,w33,w75,w133],[w177,w113,w8,w19,w11,w33,w133],[w250,w177,w8,w19,w11,w33,w47],[w8,w3,w254,w19,w11,w47,w133],[w151,w177,w8,w3,w19,w11,w57],[w176,w8,w3,w19,w11,w47],[w177,w8,w3,w141,w19,w11,w47],[w177,w8,w3,w255,w11,w133],[w180,w8,w0,w3,w11,w56,w133],[w177,w58,w8,w0,w152,w11,w133],[w177,w8,w0,w3,w11,w256,w133],[w177,w257,w8,w0,w3,w11,w133],[w180,w224,w8,w0,w3,w11,w133],[w177,w258,w8,w0,w3,w11,w133],[w177,w109,w8,w3,w11,w33,w133],[w177,w82,w8,w0,w11,w33,w133],[w177,w8,w0,w114,w11,w33,w133],[w176,w8,w0,w3,w11,w33,w47],[w177,w178,w0,w3,w11,w33,w133],[w177,w106,w8,w3,w11,w33,w133],[w177,w8,w0,w3,w55,w33,w133],[w179,w8,w0,w3,w11,w33,w47],[w177,w58,w109,w8,w3,w11,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 221 [5815489347856341810,1018347033318853442,17888084669467212603,10059805032296043865,11212671929179223078,13139798072452357003,13144986130595946089,13598814692110474089,10055301684750510268,15263183731328106722,13117686043567918931,12990104400501808992,2331209850579716970,277568540757913840,11672871739276078431,2315431106921615387,13308742314199113526,17370120965474746920,16108184056566439893,11471281445087526208,8787845702225080598,5696554483605256015,6845649486526160695,15249736853933254141,2339717593478098]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w177,w175,w8,w0,w3,w11,w133],[w176,w58,w8,w0,w3,w11,w47],[w151,w177,w79,w8,w0,w3,w11],[w176,w8,w0,w3,w11,w73],[w177,w183,w8,w3,w11,w55,w133],[w177,w8,w3,w182,w11,w133],[w151,w177,w109,w8,w3,w11],[w177,w259,w82,w8,w3,w11,w133],[w177,w260,w82,w8,w3,w11,w133],[w151,w177,w82,w8,w0,w3,w11],[w129,w8,w19,w11,w33,w47,w137],[w129,w8,w3,w19,w130,w11,w47],[w129,w8,w0,w3,w130,w33,w47],[w129,w8,w0,w3,w11,w251,w47],[w129,w63,w0,w3,w11,w47,w137],[w58,w129,w8,w0,w3,w130,w47],[w31,w129,w8,w19,w11,w47,w133],[w151,w129,w8,w19,w11,w33,w47],[w250,w129,w8,w19,w11,w33,w47],[w8,w134,w19,w11,w33,w47],[w8,w19,w130,w33,w47],[w8,w3,w19,w11,w47,w261],[w8,w3,w19,w11,w262,w47],[w8,w63,w0,w3,w130,w47],[w8,w0,w3,w11,w262,w73],[w8,w0,w3,w11,w263,w47],[w183,w8,w3,w11,w55,w47,w137],[w8,w0,w3,w11,w184,w55,w47],[w8,w0,w3,w11,w184,w47],[w50,w8,w0,w3,w11,w261],[w8,w3,w182,w11,w47,w137],[w109,w8,w3,w130,w11,w47],[w260,w82,w8,w3,w11,w47,w137],[w264,w8,w0,w3,w11,w47,w261],[w265,w8,w3,w130,w11,w47],[w8,w19,w11,w33,w47,w266,w133],[w8,w19,w11,w33,w47,w138,w133],[w8,w19,w11,w33,w138,w133],[w188,w8,w19,w11,w138,w133],[w8,w3,w19,w267,w11,w138,w133],[w187,w8,w3,w19,w11,w138,w133],[w8,w136,w19,w11,w33,w133],[w26,w31,w8,w19,w11,w47,w133],[w250,w8,w19,w11,w21,w47],[w200,w8,w19,w11,w33,w47,w133],[w8,w19,w11,w33,w47,w268,w133],[w28,w31,w8,w19,w47,w133],[w31,w8,w197,w19,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 324 [4674590709312664532,13311867402175385084,10174481540629990904,9161744377085375262,7163525509114095540,17507039391392374669,17308881145173050867,12829716627699363606,3107519194127679277,18280360317959713250,16072789751874347021,2474717003877905920,16346709515032461856,3110688475715100160,3114521240579498678,14334962296025129881,10665055044295852399,15809881204236960798,4623977117061427423,1021087752237882923,3822990649882545549,6619125286888924687,13093670476878441523,15842362739601881013,13118964739452187483,2481310711243322805,3393320650522109743,2456888565396090663,2823624982521782683,9165408133776006950,1955053785097163256,2427970280226927134,17469254249479081758,1008999867019866263,2196724222689742341,17854450888623394480,2085376797]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w198,w31,w8,w19,w11,w47,w133],[w8,w19,w190,w11,w33,w47,w133],[w8,w140,w19,w11,w33,w47],[w148,w8,w19,w11,w33,w47,w133],[w8,w218,w11,w33,w47,w133],[w8,w269,w19,w11,w33,w47,w133],[w8,w147,w19,w11,w33,w47],[w8,w141,w19,w11,w33,w47],[w178,w8,w19,w11,w33,w47,w133],[w8,w103,w19,w11,w33,w47,w133],[w8,w270,w19,w11,w33,w47],[w8,w19,w212,w271,w11,w47,w133],[w28,w8,w272,w19,w47,w133],[w8,w3,w19,w11,w150,w47],[w151,w148,w8,w3,w19,w11,w47],[w273,w260,w8,w3,w11,w47],[w8,w147,w3,w19,w11,w47,w57],[w8,w3,w141,w19,w11,w47,w57],[w8,w147,w274,w19,w11,w47],[w8,w3,w19,w275,w11,w47],[w8,w63,w0,w152,w11,w47,w133],[w181,w8,w0,w3,w11,w47,w133],[w82,w8,w0,w152,w11,w57,w133],[w276,w8,w0,w3,w11,w47,w133],[w277,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w33,w278,w133],[w250,w106,w8,w3,w11,w47],[w8,w63,w0,w11,w235,w47,w133],[w58,w8,w182,w11,w47,w133],[w58,w8,w147,w0,w274,w11,w47],[w8,w192,w0,w3,w11,w47,w279],[w151,w8,w192,w0,w3,w11,w47],[w79,w8,w147,w0,w3,w11,w47],[w183,w280,w8,w3,w11,w47,w133],[w280,w8,w0,w3,w11,w194,w133],[w151,w183,w8,w3,w55,w47],[w281,w183,w8,w3,w11,w47],[w148,w147,w0,w3,w11,w47],[w82,w8,w282,w11,w47,w133],[w82,w8,w182,w11,w47,w133],[w273,w8,w3,w182,w11,w47],[w151,w8,w3,w182,w11,w47],[w109,w8,w147,w3,w11,w47],[w82,w8,w147,w0,w3,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 340 [153894378679906783,6498939818997965342,6132598809649885407,1009404588918440434,4476824873727036936,16285827757111976667,63854145869832705,9232944386669498894,2336840475618713824,17362772944897452800,17294670506782556390,3387673609058844825,6212261815527039803,17461878468390144773,12986528065264913,1019697183250711010,15842271703824654987,1373018653622579938,10660143099469312002,15759117612986616499,13065842825035464114,1031525872648815857,5677490233995555531,5598879011230689268,3833604580270202667,15782035794989887955,12989014991374791987,7391829702597126071,6224486859442098468,5814341632932533045,6139405988481521877,3695189746929169519,6591963063727189845,10021057256729312123]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 380 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w22,w8,w0,w4,w3,w11,w47,w133],[w8,w0,w4,w3,w11,w194,w133],[w8,w0,w3,w10,w11,w47,w133],[w31,w8,w0,w4,w3,w11,w47,w133],[w8,w63,w0,w4,w3,w11,w47,w133],[w58,w8,w0,w1,w11,w47,w133],[w8,w0,w3,w11,w283,w47,w133],[w284,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w285,w133],[w286,w8,w0,w3,w11,w47,w133],[w0,w3,w6,w11,w18,w47,w137],[w8,w0,w6,w19,w11,w18,w47,w133],[w8,w6,w19,w11,w18,w47,w133],[w25,w8,w0,w6,w11,w18,w47,w133],[w25,w8,w0,w6,w11,w47,w133],[w8,w0,w3,w60,w18,w47,w133],[w22,w8,w0,w3,w18,w47,w133],[w151,w8,w0,w3,w6,w11,w18,w47],[w161,w8,w0,w3,w6,w11,w18,w47],[w8,w0,w61,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w194,w133],[w8,w195,w0,w3,w6,w11,w133],[w64,w129,w0,w3,w6,w11,w47,w133],[w64,w8,w0,w6,w19,w11,w47,w133],[w64,w8,w6,w19,w11,w47,w133],[w22,w64,w8,w0,w3,w47,w133],[w8,w6,w19,w11,w47,w53,w133],[w58,w8,w0,w6,w11,w47,w53,w133],[w8,w0,w3,w60,w11,w47,w53,w133],[w8,w0,w3,w11,w21,w47,w53,w133],[w22,w8,w0,w3,w11,w47,w53,w133],[w129,w0,w3,w6,w11,w47,w137],[w129,w8,w6,w19,w11,w47,w133],[w58,w129,w8,w0,w6,w11,w47,w133],[w129,w8,w0,w3,w60,w11,w47,w133],[w129,w8,w0,w3,w11,w21,w47,w133],[w22,w129,w8,w0,w3,w11,w47,w133],[w8,w6,w19,w11,w47,w137],[w58,w8,w0,w6,w11,w47,w137],[w8,w0,w3,w6,w11,w21,w47,w137],[w8,w0,w3,w11,w21,w47,w137],[w22,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w6,w130,w11,w47],[w8,w0,w60,w6,w19,w11,w47,w133],[w8,w0,w19,w11,w21,w47,w133],[w22,w8,w0,w6,w19,w11,w47,w133],[w22,w8,w0,w19,w11,w47,w133],[w8,w0,w6,w193,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1256 [4702075714558631971,4617880005804941582,7328961976373482518,3751856110357840150,3761426328332735541,234808768350339857,16443261108144452450,2612286126592025616,148130264769053247,4847374950703353092,3842612498472324787,4621866077335606118,3813157131458458434,10149794922114007910,12985905286869281621,3099709513851477509,4853523875901751360,4899988825981510771,4805587385138036800,4842536534574949378,6150750830110979683,2178846084323208171,14107657907950762001,4328243088242443187,14454650465828958480,15859903942109167747,3399091997967047976,4382270455216607252,9491652134093656776,3004731074933817870,11219021264017619099,30167571785882470,12828521403490075122,10088175608124676537,12988668433250616248,16627570859326979,64095068330466875,3331416825417413552,2245924002158677493,284522754292589829,193901143840531755,451507998916915355,8133520581040780318,452119242528391863,20097371752916033,72354466475216388,51774469265494803,4612882290904675380,2349515344522607872,15344963066452417320,698765684275947524,828551284586323458,445623326886462080,19615475377029136,16168680027935993915,4268115084150047664,4543374476408011520,1052463187550212097,12853619790849438177,13168813410020924201,3392446456649613592,2738491536995386936,2493061909942581425,1218753636353445527,13375478700194787833,13123941276222174099,11171660472986051513,13975122211296649371,16841740741522856859,12747917830357201904,17309026849147262056,1410477882369851138,2456201363092403089,16225364116474229441,17560134602413629936,4278748481377152788,17443112481458365361,4896170796858942166,1347334273558604578,12877588078699655526,4270804397374747170,195050007125769003,184206696459583823,9845705294737505472,3137653803876791211,7364142004851194683,12691724475422150275,4261156468311405498,4265953624676610273,4543634005558471483,12890341374875987983,580441886574162866,13713304669738102792,5550321963509235462,4612828201884844260,14900726715741431540,13899510602968130222,5827812743013777588,15041126319848739845,2660463334931300540,14808046392593564365,13380838474334809304,12835456522340212979,2373999540084805443,12830539812640918340,16211552371616776435,2373413637765137744,18424806597379211184,7872940659750235392,811690574169276644,64283928553213396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w287,w6,w19,w11,w47,w133],[w26,w8,w6,w19,w11,w47,w133],[w26,w6,w19,w11,w47,w133],[w8,w288,w6,w19,w11,w47,w133],[w8,w60,w6,w19,w11,w47,w133],[w8,w6,w19,w11,w21,w47,w133],[w8,w19,w11,w21,w47,w133],[w22,w8,w6,w19,w11,w47,w133],[w22,w8,w19,w11,w47,w133],[w289,w8,w6,w19,w11,w47,w133],[w8,w149,w6,w19,w11,w47,w133],[w8,w6,w19,w11,w47,w111,w133],[w196,w8,w6,w19,w11,w47,w133],[w202,w8,w6,w19,w11,w47,w133],[w8,w6,w193,w19,w11,w47,w133],[w28,w8,w6,w19,w11,w47,w133],[w8,w6,w197,w19,w11,w47,w133],[w198,w8,w6,w19,w11,w47,w133],[w135,w8,w6,w19,w11,w47],[w8,w6,w19,w46,w11,w47,w133],[w8,w6,w19,w11,w47,w57,w133],[w96,w8,w6,w19,w11,w47,w133],[w102,w8,w6,w19,w11,w47,w133],[w151,w8,w6,w19,w11,w47],[w22,w8,w0,w3,w14,w11,w47,w133],[w290,w8,w0,w3,w6,w11,w47,w133],[w29,w8,w0,w3,w6,w11,w47,w133],[w30,w8,w0,w6,w11,w47,w133],[w8,w99,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w291,w11,w47,w133],[w8,w292,w0,w3,w11,w47,w133],[w22,w8,w0,w3,w11,w47,w56,w133],[w8,w0,w152,w6,w11,w47,w133],[w8,w0,w3,w293,w11,w47,w133],[w8,w221,w0,w3,w11,w47,w133],[w8,w0,w3,w6,w11,w222,w47,w133],[w22,w224,w8,w0,w3,w11,w47,w133],[w196,w224,w8,w0,w3,w11,w133],[w224,w8,w0,w3,w6,w11,w57,w133],[w22,w58,w8,w0,w6,w11,w47,w133],[w22,w58,w8,w0,w6,w47,w133],[w58,w8,w0,w149,w6,w11,w47,w133],[w196,w58,w8,w0,w6,w11,w47,w133],[w58,w8,w0,w6,w11,w47,w57,w133],[w102,w58,w8,w0,w6,w11,w47,w133],[w151,w58,w8,w0,w6,w11,w47],[w8,w0,w60,w6,w11,w47,w73,w133],[w22,w8,w0,w6,w11,w47,w73,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1477 [12948046498257574690,7615604435824896432,16328765976484981174,2332691022221289904,16315149640613099954,7617327927082009108,2381886672845285814,5696532783705224511,17794333481944759849,7938076383269510923,3005706035520152173,2171777231176477007,12853838532974326331,809273709590945321,16086340770853489467,17794760075637695584,2349524079402528827,4270450531915292896,17356885106261930464,4252450095119775764,13582587129906607349,9922163493756241920,11197808179603520267,5479556963266930696,5513238007384638783,6214694843981497151,4967666467680056309,5812441673333301003,1724887474934861819,7345626101084142064,12948427281387259904,11206001917077074633,9240021607417230262,4260672307256572672,17559600045756186639,18424292024952765317,12691288557896072101,14264482473788444451,15560981588912328530,2374452192193413040,17310590074349543227,18424231520403143443,1145585928361753362,1107620504590596594,18086584677924098128,16150078862007992571,153268595265138529,4251469173618313998,11034128805784455936,12843029852830407579,9152580159909579193,11212558036341819829,11175388809945919615,13142545733485235099,4295092116082724449,17320956983472426651,1162495724142685287,9152048483344691771,6981617507534308279,4268175752923524667,1853371625688458907,3593593895011130220,11211995086388398515,13382832268802461966,1837202740936815545,801676892748016930,5103182223891478194,7070666945678213300,1020102935112198559,2307569710857724523,4255374641990903794,2787977325330411746,6265300925563152398,2309819622594251554,11177407685875660386,1021858915163454306,16328690722244599846,11180663929413183921,3005276007250374882,3143325563497913118,2625487680714218254,7721565164057828203,11180663963576283803,3126957614932013794,3108217783441909403,7616360337364393739,13380928046263642550,1157717272337954409,16069897348069738928,16184529864966933553,4495683809372670384,5840725198614441057,2442652197598926581,7380671580170558966,6921891460528409008,792651539032466048,698643011070855759,6921576193074793986,43644040424326240,12843029236526199195,2788461603838437817,1052453692348858523,12725767275401943893,7719805139634665913,2788409227250938571,10027460867580354318,14677776692804907746,14638090945639791792,526839730251624482,154514968332627851,2561157851371414770,2324203938604069441,4846542479701115460,4833739061277622642,14143102610822014052,698105222890792483,4611937120271204461,2603327196184720995,12845305052188905019,4844574950711099651,19140766730595243,10457625658670854435,3718584307063792273,15789976617758036145,8138525630259736843,5310145332261034394,6143105269276283715,17630373475098108436,1235168552377530992,5384814358641751362,6061265328215767963,6560374325060989169,1109044337942680501,3540730594220519943,15871867156895388454,6980970977161846294,6061268791045715473,4806479374681240161,4268149926614750267,4251463278946630468,1590126959374868283,3119236096441500084,5527574922082397084,16858172029608962606,11651158656857424228,952]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w8,w0,w149,w6,w11,w73,w133],[w102,w8,w0,w6,w11,w73,w133],[w8,w0,w6,w294,w11,w47,w133],[w151,w8,w0,w6,w11,w47,w73],[w8,w0,w3,w60,w21,w47,w133],[w8,w0,w3,w60,w11,w47,w111,w133],[w202,w8,w0,w3,w60,w11,w47,w133],[w22,w8,w0,w3,w21,w47,w133],[w8,w0,w3,w149,w11,w21,w47,w133],[w196,w8,w0,w3,w11,w21,w47,w133],[w151,w8,w0,w3,w6,w11,w21,w47],[w25,w8,w0,w11,w21,w47,w133],[w151,w8,w0,w3,w11,w21,w47],[w8,w0,w3,w11,w199,w21,w47,w133],[w200,w8,w0,w3,w11,w21,w47,w133],[w201,w8,w0,w3,w11,w21,w47],[w8,w228,w3,w6,w11,w47,w133],[w22,w8,w0,w3,w11,w47,w111,w133],[w22,w202,w8,w0,w3,w11,w47,w133],[w151,w22,w8,w0,w3,w6,w11,w47],[w22,w8,w228,w3,w11,w47,w133],[w22,w8,w229,w3,w11,w47,w133],[w22,w8,w0,w162,w11,w47,w133],[w22,w8,w0,w3,w11,w47,w144,w133],[w22,w8,w0,w3,w11,w203,w47,w133],[w22,w8,w0,w3,w11,w47,w204],[w151,w22,w8,w0,w3,w11,w47],[w8,w0,w3,w6,w11,w205,w133],[w8,w0,w3,w6,w206,w11,w133],[w289,w8,w0,w3,w149,w11,w47,w133],[w196,w289,w8,w0,w3,w11,w47,w133],[w8,w3,w6,w231,w11,w47,w133],[w8,w0,w3,w6,w11,w208,w47,w133],[w8,w0,w3,w149,w11,w111,w133],[w8,w0,w3,w149,w6,w11,w57,w133],[w209,w8,w0,w3,w6,w11,w47,w133],[w151,w8,w0,w3,w6,w11,w47,w111],[w209,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w47,w111],[w8,w0,w3,w6,w11,w210,w47,w133],[w196,w102,w8,w0,w3,w6,w11,w133],[w151,w196,w8,w0,w3,w6,w11,w47],[w8,w0,w3,w11,w210,w47,w133],[w196,w102,w8,w0,w3,w11,w133],[w151,w196,w8,w0,w3,w11,w47],[w8,w0,w3,w6,w11,w211,w47,w133],[w8,w0,w6,w11,w295,w47,w133],[w8,w0,w3,w11,w216,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 919 [17559987512621000977,16259981691547931677,1808494322115810224,12037915307086035377,9659732682072593408,13297625257170198756,5736664308964336295,12955635272673535218,50067614887724199,11813099237596520203,12947852999010557499,1005725739241418931,12794458041664140593,12123433770057438000,4662708877512798459,6365932129565548548,107819003836440072,4014172938533290816,1105114685666321311,13296420008346288853,3267658777243790170,4295047301471527865,6031364484578881715,17526614689510001467,7830140246000000837,17912490897351178335,426148026355156253,5899449683982364219,1097527264357245873,2178391174252142064,1217430108482286095,4675082909713151010,4269759021045601204,16409182860587217579,17560577635778232561,4257401636122529536,4878437786570699840,18103134850437592129,12830507106369254330,6143951903332745971,5705273149897383414,15560943536132285685,5899435083687797307,4297476047243555762,12745349341818106427,3331491591978156259,2458408295791398405,4656812330678302020,5692566444042825812,16168169313646170119,452119183204156080,291439249301988422,5695276790311936064,1239686239247089672,4009311993264865347,1049779712247772171,809268813722005985,1372255430886240481,12037864869877879601,13637426385591303937,1842273560290853091,1004499397197566897,2160163178810379206,6969051477301096325,13150231924003900171,10026975911256984400,1235168567401396154,6535474387669616228,13237581658182284548,14526281133801663655,13061926252376704710,88729972880439223,12865078840295235651,8575702134320299836,12746635198887900245,12323062880572695475,16232117778326497973,12037859784672743601,3223024739579049124,12994365742215541810,12086108510325752295,815349492078555615,16150097795811946596,1216046707841699857,12686642426100466484,4684943468488720137,336550901708808256]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w217,w8,w0,w3,w11,w47,w133],[w148,w0,w3,w6,w11,w47,w133],[w109,w8,w3,w6,w11,w47,w133],[w82,w8,w0,w6,w11,w47,w133],[w8,w0,w3,w153,w11,w47,w133],[w232,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w6,w11,w47,w57],[w8,w0,w3,w219,w11,w47,w133],[w8,w0,w3,w220,w11,w47,w133],[w8,w0,w114,w6,w11,w47,w133],[w8,w0,w3,w296,w11,w47,w133],[w8,w0,w3,w297,w11,w47,w133],[w8,w147,w0,w3,w6,w11,w47],[w151,w8,w0,w3,w11,w298,w47],[w299,w8,w0,w3,w11,w298,w47],[w8,w0,w3,w11,w300,w133],[w301,w8,w0,w3,w11,w47,w133],[w302,w8,w0,w3,w11,w47],[w8,w0,w303,w19,w11,w47,w133],[w8,w303,w19,w11,w47,w133],[w8,w3,w19,w11,w47,w304,w133],[w305,w0,w3,w11,w18,w47,w133],[w305,w0,w3,w11,w47,w133],[w65,w147,w0,w3,w11,w47],[w8,w0,w3,w11,w18,w194,w133],[w8,w195,w0,w3,w11,w18,w133],[w64,w0,w3,w11,w18,w47,w53,w133],[w64,w129,w0,w3,w11,w18,w47,w133],[w64,w0,w3,w18,w47,w57,w133],[w64,w0,w3,w11,w234,w18,w47,w133],[w49,w64,w0,w3,w11,w18,w47,w133],[w8,w3,w19,w11,w18,w47,w53,w133],[w25,w8,w0,w3,w11,w47,w53,w133],[w129,w0,w3,w11,w18,w47,w137],[w129,w8,w3,w19,w11,w18,w47,w133],[w25,w129,w8,w0,w3,w11,w47,w133],[w8,w3,w19,w11,w18,w47,w137],[w8,w0,w3,w11,w18,w21,w47,w137],[w25,w8,w0,w3,w11,w18,w47,w137],[w25,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w130,w11,w18,w47],[w8,w0,w3,w130,w18,w47],[w26,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w193,w18,w47,w133],[w28,w8,w0,w3,w18,w47,w133],[w8,w0,w3,w233,w11,w18,w47,w133],[w26,w8,w3,w19,w11,w18,w47,w133],[w8,w19,w11,w18,w33,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1430 [4612882296795841056,17337452610964435219,2478705892011328285,15897563093081203302,2158726569655079271,13382817788032611973,1517909935169518000,7353000576683192549,3990389600195138907,5883141415851897011,1540633060219489045,13117671928863417409,16407196301011164256,12763527082331554627,12985007212789971811,6180379042020018874,4611883119650685748,827833800765162251,2160163162664297995,2862541491156254613,6652343846745887199,46426192009509109,7151720633227818036,4261567295097844790,12916325113724797872,4630847964068426803,13453434844512010340,11177388956441501770,1536312693149077915,1202990625533669555,797138531587798068,2532051099632448577,12763519185561139985,12370051244406559763,3989794873569524,4746660622780369080,1943527018589792386,13238524984277076091,4756453196797348023,9077582013051104,2678302608417173589,13453848491596448316,8888182680200947853,1441223213454725449,18018813780968982,4746864388414399204,16160046036914553856,2307042800342024880,93092025394741252,2934691233865460510,2443396366521608322,13596591026327399610,6980335891372358840,2891346319937052719,63369382418479880,2513041667081125892,584911603309356098,3098509605758656800,1936585086277263840,1157456853355856230,144711127674327822,4612293912532496918,16166591428601843265,3099884193783545874,8160527051763964740,4612812211114345495,296679024275570990,4612882579203556416,289356552013236736,16768027595542934964,5238947705111445569,1027172576010306560,7002541369413610359,3099233024828928224,3098773692018141956,3761646986538975488,4805388082492740320,73259579077825555,16501282885544575246,5842387333412048912,10030367418745993263,12758698912958747744,16069671587263091378,17631367088375209809,3401133549323235122,17487199589058670899,17662540521940597043,72580804954355756,9404273654225644558,16999824716031222239,459669198618964530,2371205003362021163,4301773436686959136,9363547709264716255,12828539300104604463,7363967207203320634,5899588555854556035,8511225710721400847,15277344907014288048,12745251778514387972,2315378366061216709,17053459158080856544,8210128424018365164,2255491994520322125,4349058596420079015,14106896638221680732,6205382908221244357,13868305046575186479,12596228000304982542,2536155517037002848,3318788166699051933,15986668212581217771,17199359256086733024,1075061860433193745,13055631721628610684,206059821707194046,436888131543499755,17487557584710730290,360326671790063426,803088791208069150,9259928943136518160,1010396339011002880,235057746]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w8,w19,w11,w18,w21,w47,w133],[w8,w3,w193,w19,w18,w47,w133],[w28,w8,w3,w19,w18,w47,w133],[w8,w3,w233,w19,w11,w18,w47,w133],[w8,w3,w197,w19,w11,w18,w47,w133],[w198,w8,w3,w19,w11,w18,w47,w133],[w135,w8,w3,w19,w11,w18,w47],[w8,w3,w19,w18,w47,w57,w133],[w96,w8,w3,w19,w18,w47,w133],[w151,w8,w3,w19,w11,w18,w47],[w8,w3,w19,w11,w234,w18,w47,w133],[w8,w3,w19,w11,w47,w92,w133],[w49,w8,w3,w19,w11,w18,w47,w133],[w49,w8,w3,w19,w11,w47,w133],[w161,w8,w3,w19,w11,w18,w47],[w42,w8,w3,w18,w47,w57,w133],[w96,w42,w8,w3,w18,w47,w133],[w42,w8,w3,w11,w47,w92,w133],[w49,w42,w8,w3,w11,w18,w47,w133],[w49,w42,w8,w3,w11,w47,w133],[w8,w0,w3,w152,w11,w18,w47,w133],[w8,w0,w3,w222,w18,w47,w133],[w8,w306,w0,w3,w18,w47,w133],[w8,w0,w3,w11,w307,w47,w133],[w8,w308,w0,w3,w11,w18,w47,w133],[w8,w308,w0,w3,w11,w47,w133],[w224,w8,w0,w3,w18,w57,w133],[w49,w224,w8,w0,w3,w11,w18,w133],[w49,w224,w8,w0,w3,w11,w133],[w25,w8,w0,w11,w33,w47,w133],[w49,w8,w0,w3,w11,w33,w47,w133],[w49,w58,w8,w0,w3,w11,w47,w133],[w96,w8,w0,w3,w18,w21,w47,w133],[w8,w0,w3,w11,w234,w21,w47,w133],[w49,w8,w0,w3,w11,w21,w47,w133],[w161,w8,w0,w3,w11,w21,w47],[w96,w25,w8,w0,w3,w18,w47,w133],[w25,w8,w0,w3,w11,w234,w47,w133],[w49,w25,w8,w0,w3,w11,w47,w133],[w161,w25,w8,w0,w3,w11,w47],[w151,w25,w8,w0,w3,w11,w47],[w151,w8,w0,w3,w11,w18,w47,w73],[w8,w0,w3,w11,w234,w18,w73,w133],[w8,w0,w3,w11,w309,w18,w47,w133],[w161,w8,w0,w3,w11,w18,w47,w73],[w8,w0,w3,w55,w18,w47,w133],[w8,w0,w310,w3,w18,w47,w133],[w8,w0,w3,w11,w93,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1029 [2159517931411624012,9321337791774062006,7052453531673780703,8205381920052217230,6341474955146299472,1058483263826300463,1010565217810180894,13108604154452926699,1292164099178352878,17200994164976708587,16216897867194561264,13741941426788568811,199880151652849262,2553786342671320043,2536348347946902607,2157842516196667056,16082972380126784311,4327402917023659121,3071408895095745340,7142255061815441448,1229026819269748278,2159171895178384981,3545269017694890839,76192720106160213,6982301193215205478,8205310066522535430,16163666117736599046,9044029943579585,8205368328377742059,7279399615416741687,7288554077135737653,7300641087065105958,3530974871832100878,10327023767769870815,7401417432291803189,153234543156080866,1111843364148417510,12720260876481154670,10177904313865546626,6352419374625738795,2679288526488564191,1592401755003479515,5985654531161064718,72344910259494419,1468502246191022097,2675442803805590546,3077553955473281301,4931687130709963012,1243568589571626001,1098339637160264020,2350112705828820254,2158184029551659811,1248026311123870695,6125198070340989717,5700982070916401,12700207025135419649,3760863104521556290,1518312673623822901,15866467543685989460,12845167810934187023,13453414357737414832,17429392417731222858,1589231570103570792,7700083558380343649,3681310131382211350,16236012247479043649,4648853197618024800,1539671077679145092,4257209031995039216,7052372523233976500,3882373316206571534,622920710743783827,13090706374750948702,3501466869234502874,50419639006745184,2308142122566986518,2702869699541774856,4632041174179871577,4635386276107968640,18099409584085349376,6429264885369633685,8888271219629428214,1247801790620306969,6004166161845130069,1172077201622870361,5848771496061820944,2748131745411977697,12701594956416241941,4369242]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w8,w0,w311,w3,w11,w18,w47,w133],[w8,w0,w311,w3,w11,w47,w133],[w50,w8,w0,w3,w18,w57,w133],[w49,w50,w8,w0,w3,w11,w18,w133],[w49,w50,w8,w0,w3,w11,w133],[w148,w0,w3,w11,w18,w47,w133],[w109,w8,w3,w11,w18,w47,w133],[w151,w8,w0,w3,w18,w47,w57],[w8,w0,w3,w234,w18,w57,w133],[w161,w8,w0,w3,w18,w47,w57],[w151,w96,w8,w0,w3,w18,w47],[w161,w96,w8,w0,w3,w18,w47],[w269,w0,w3,w11,w18,w47,w133],[w49,w102,w8,w0,w3,w11,w133],[w151,w8,w0,w3,w11,w47,w92],[w151,w49,w8,w0,w3,w11,w18,w47],[w151,w49,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w18,w235,w47,w133],[w8,w0,w3,w11,w234,w92,w133],[w238,w8,w3,w11,w18,w47,w133],[w161,w8,w0,w3,w11,w47,w92],[w312,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w160,w11,w18,w47,w133],[w49,w313,w8,w0,w3,w11,w133],[w161,w49,w8,w0,w3,w11,w18,w47],[w161,w49,w8,w0,w3,w11,w47],[w8,w0,w3,w160,w11,w47,w133],[w314,w8,w3,w11,w47,w133],[w8,w315,w3,w11,w33,w47,w133],[w58,w8,w315,w3,w11,w47,w133],[w151,w8,w315,w3,w11,w47],[w8,w0,w162,w19,w11,w47,w133],[w8,w162,w19,w11,w47,w133],[w42,w8,w162,w11,w47,w133],[w8,w3,w162,w163,w11,w47,w133],[w316,w8,w3,w162,w11,w47,w133],[w8,w0,w162,w11,w33,w47,w133],[w151,w8,w0,w3,w162,w11,w47],[w8,w0,w162,w163,w11,w47,w133],[w8,w162,w163,w11,w47,w133],[w316,w8,w162,w11,w47,w133],[w317,w8,w0,w162,w11,w47,w133],[w8,w0,w162,w11,w23,w47,w133],[w48,w8,w0,w162,w11,w47,w133],[w8,w0,w162,w11,w21,w47,w133],[w151,w8,w0,w162,w11,w47],[w8,w3,w19,w11,w47,w239,w133],[w8,w0,w3,w11,w33,w47,w239,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1503 [3751853647509541648,2598931443042094900,1896280789082653201,1518083477202081326,17389859542473584977,16237251346337716816,1604431875692159216,6982099021016983328,6580129674004981093,3678972920520318581,12969482185899996758,6681010538864289719,6004158465064991534,1518083957214688677,8871619803435062558,6681010560966744699,6438192920223447854,1062857964641818021,3683386239780702990,385254291661709435,2320501808025481904,6004166173926744387,1248026255360405877,6510651980956114454,3626539340587823327,17030275014142448948,17050882952257229648,2157861062954498683,17849935021918550824,6519989278978570013,16254377301561146101,2167730412419617104,1392490053797630293,6994623615272178001,6139342484753550934,6509244605526040539,13453700878449043379,6318802224889847645,5072235512510679890,5815461770883900433,16210899640040444391,2158648446088884235,1521674836040947544,6436416572148015457,8929528082792491790,3078137479996554426,8887015281507271135,12086108095109238651,2157424680368276309,855954835391253431,12370053807965164646,16365538444917667156,3882438312267554320,3835751528130491153,6859845569146991377,14705680927383904084,3544708240991608780,7157692307604747579,1203890090709038390,5996089059940045617,13059125397500769035,10073330510706970195,4087212251843025459,13068520104979542987,1096621919350524725,6319428043480980283,1458623266036364595,135390979388285254,6219392212906676246,18107561671517412884,5792017385980107535,4322049560093516033,1131450585688648802,1177128610218195809,29306381701677414,99089839042527494,3332911401111131156,16231276539719598401,4747149927988126017,1100280466671680507,1418980313362666571,13120458320083226171,6030901590935419667,807183041942664507,5625905311294510347,12978833421175231042,13453411059106071472,793390960842134858,2324899745925256661,1131530532430299474,2162858136338844174,11164618038876048570,226670735325335300,3747074812787556421,1014451319586502011,16240368637636056084,1465431361136648546,8133301002326197790,6997251397828849913,12766732073687929185,4289711584165368520,12948046502476995631,5039921704132419056,7019565766326972639,12319796441050799894,3333438747902875157,4689395175754109969,16232016773839405537,8133291200627804993,12970670466203186250,12978833421121104915,13048119170248164274,4280078139370063187,4945204158682895332,4687758702697922881,306594721101323841,6163209028358687758,4268020755813065828,5344459920489472341,12994189928423532724,11911099935917559743,17621401768288408580,5166442802297089968,6076635006049277067,6122519577764234209,1179961683241734754,5726590955039536463,598425536005]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w58,w8,w0,w3,w11,w47,w239,w133],[w8,w3,w240,w11,w47,w133],[w127,w8,w19,w11,w33,w47,w133],[w135,w127,w8,w3,w19,w11,w47],[w151,w127,w8,w3,w19,w11,w47],[w318,w8,w3,w11,w47,w133],[w8,w0,w3,w61,w11,w47,w53,w133],[w129,w8,w0,w3,w61,w11,w47,w133],[w8,w0,w61,w19,w11,w47,w133],[w8,w61,w19,w11,w47,w133],[w8,w195,w0,w3,w11,w194,w133],[w319,w8,w0,w3,w11,w47,w194],[w319,w8,w0,w3,w11,w194],[w8,w3,w19,w11,w47,w194,w133],[w42,w8,w3,w11,w47,w194,w133],[w224,w8,w0,w3,w11,w194,w133],[w50,w8,w0,w3,w11,w194,w133],[w320,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w47,w194],[w8,w0,w3,w11,w194,w137],[w8,w0,w3,w19,w11,w194,w133],[w8,w3,w19,w11,w194,w133],[w42,w8,w3,w11,w194,w133],[w321,w8,w0,w3,w11,w194,w133],[w320,w8,w0,w3,w11,w194,w133],[w151,w8,w0,w3,w11,w194],[w322,w8,w0,w3,w11,w194],[w8,w0,w3,w11,w194,w133],[w64,w8,w195,w0,w3,w57,w133],[w319,w8,w195,w0,w3,w11],[w8,w195,w0,w3,w11,w137],[w8,w195,w3,w19,w11,w133],[w151,w8,w195,w0,w3,w11],[w64,w8,w147,w0,w3,w11,w47],[w64,w147,w0,w3,w11,w47],[w64,w8,w0,w3,w130,w47],[w319,w64,w8,w0,w3,w47,w57],[w64,w8,w3,w19,w11,w47,w53,w133],[w64,w129,w8,w3,w19,w11,w47,w133],[w26,w64,w8,w0,w3,w11,w47,w133],[w28,w64,w8,w0,w3,w47,w133],[w26,w64,w8,w3,w19,w11,w47,w133],[w28,w64,w8,w3,w19,w47,w133],[w64,w8,w3,w197,w19,w11,w47,w133],[w198,w64,w8,w3,w19,w11,w47,w133],[w64,w8,w3,w19,w47,w57,w133],[w42,w64,w8,w3,w47,w57,w133],[w323,w8,w0,w3,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1736 [5630275949662856214,2441281474044647695,18313447522395283246,10524334093681364745,8008901867228628450,13076471027402612822,364234246307128577,12817291822875290382,16169666909517782543,6981254969743619619,6946299276345630947,16198186787237460742,2308568720582145777,6391457941160801550,5625002191821474995,12817618052318297619,6079678206744703411,1180142053332029275,814187849002125491,288999686583901004,51141265254785088,8936403900626641454,5480326721568441348,14650011804805057547,2368930650674727156,15776172295638229472,16153037476889485067,1441454328077360668,1217102257494024257,2162646191987229360,3099233025582706948,12932931030941203204,5166755204195652071,4620730465169945691,7574474049355530304,2162853995989975108,2162989352970055903,16429201827083010052,4630228457469200306,16145411688057692256,433228621952327715,4702109923992011262,144728723637330241,4611936767275435012,17311296191278526528,1347108545425930525,13092866017240093492,4612813297356248677,16150486612021609472,289993117446517426,8407001429441380928,4674871919531393719,2196410473402875968,3772687951280720723,4629771061098045492,84161098300658752,6918286777478308193,12709967807243182337,193655909303462658,1170481472867578544,16595207931457201686,16070532598958661121,4805446372732323985,136812293030699232,16166565876454254110,12817277939731001359,4637301621069172226,18542294109281070,289359232217746708,4629771077743140928,7356173980419507204,12818394302353317360,5069745922887804002,4717263760789812806,8358751294327907430,16070016984474845879,4612816328795899537,322952177861460992,18018927472804894,4746864394703975140,7362086535583981632,16153051827669217323,16574982759239392866,2188797110233773569,4689420416814441184,193731844615717344,16457387669714895876,4629775184832774146,1157498431678448704,724519888904785968,8146450167530324705,4631058288037855920,10055288939893228548,4908365170852191049,18085455553644891,3680304235530829828,16365519275701571841,10599557087233063169,4121076439708775169,2175995122684039904,3115930066891800320,3315544341096576224,20833881380945411,3459894824189053444,4612844921722997643,18085455553643316,5197796101959073796,12817279732996502016,6561263667993189879,209994282750051419,9241426050800732932,4612812193279509220,16882321563997985627,5022739738625572929,17429011436522046464,4773890372877345905,4746869691887140868,18019504593125856,4746864394703844068,17849138170771398720,13308322914042435869,13237688646481262519,3485845604212686855,3704642745848105139,4716500547232985193,13869999667962389291,9001289275697560599,8970059987785048094,2157334173263054784,2534593289782419433,13942027101037077302,16103762516890116583,16183999678363714449,17431112523663407040,2864397335835058906,3702619828897955875,72955758086325762,14294426318414438496,6980685421154000743,1158284926770012417,1239246653819642112,2608501224376644419,12369893139893452891,1563951597614129474,23387]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w64,w8,w0,w3,w152,w11,w47,w133],[w64,w8,w0,w3,w222,w47,w133],[w224,w64,w8,w0,w3,w57,w133],[w324,w8,w0,w3,w11,w47,w133],[w64,w8,w0,w3,w55,w47,w133],[w50,w64,w8,w0,w3,w57,w133],[w109,w64,w8,w3,w11,w47,w133],[w151,w64,w8,w0,w3,w47,w57],[w8,w244,w3,w11,w33,w47,w133],[w58,w8,w244,w3,w11,w47,w133],[w8,w244,w3,w11,w57,w133],[w151,w8,w244,w3,w11,w47],[w8,w168,w19,w11,w47,w133],[w8,w0,w168,w11,w33,w47,w133],[w58,w8,w0,w168,w11,w47,w133],[w8,w0,w3,w11,w170,w47,w133],[w8,w0,w3,w168,w11,w57,w133],[w151,w8,w0,w3,w168,w11,w47],[w8,w168,w169,w11,w47,w133],[w8,w0,w168,w11,w170,w47,w133],[w245,w8,w0,w168,w11,w47,w133],[w8,w0,w168,w11,w57,w133],[w151,w8,w0,w168,w11,w47],[w8,w3,w19,w11,w246,w47,w133],[w8,w0,w3,w246,w33,w47,w133],[w58,w8,w0,w3,w246,w47,w133],[w325,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w246,w73,w133],[w151,w8,w0,w3,w11,w246,w47],[w151,w8,w0,w3,w246,w47],[w247,w8,w0,w3,w11,w246,w47],[w8,w3,w19,w246,w47,w133],[w8,w0,w3,w246,w170,w47,w133],[w325,w8,w0,w3,w246,w47,w133],[w8,w0,w3,w246,w73,w133],[w247,w8,w0,w3,w246,w47],[w326,w8,w0,w3,w57,w133],[w151,w326,w8,w0,w3,w47],[w327,w326,w8,w0,w3,w47],[w326,w8,w3,w19,w47,w133],[w248,w8,w3,w11,w47,w133],[w249,w8,w19,w11,w33,w47,w133],[w249,w8,w3,w19,w11,w57,w133],[w151,w249,w8,w3,w19,w11,w47],[w249,w8,w0,w3,w11,w33,w57,w133],[w151,w249,w8,w0,w3,w11,w33,w47],[w249,w8,w0,w3,w11,w33,w75,w133],[w250,w249,w8,w0,w3,w11,w33,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1907 [2537657304494063794,12903262852083283163,15798085825286845205,12623050695705156369,2167838566948488222,307146584969077014,288797784318936096,107524408589626283,16258522639667105281,1153678247694765570,1009053706916847662,13670130296886046833,7328220056921367837,18162554623363341159,13093764832127423763,5799244379394354693,14684966780515529440,12773334973480139520,795832061172567056,13806081575533228337,12927074480430117296,1228229339456967472,13147708504023281971,3530173055413849648,15788453830116051723,12787709120745779675,17515821764857389437,3545653631484473792,7042980764955909687,3656828662322996086,11293508939850343603,14673741962274576947,12946928412453935667,4445980045814086840,4148901100769174491,10485428469245933491,3658017100787686962,7646532420260213278,4008730364463854009,1066245564950363982,5274050562132609803,1006998767476409161,7177081874959768567,13312986366740728630,10607396640607383824,4870940074360310585,13788149638138755266,15906731569460605364,10611401385400291514,311593028354631061,16650119083301975467,12804149484618716336,3581684535448941364,7040462244316836275,17632497556333962102,10608590948984638376,13804538684094855694,3644746438636442803,4148760809328998670,14103473647899593044,16369479366229473554,15716982952776577731,5635902020456067513,1066245564951142879,1373792214859057931,17802159302706273171,3918988323976175387,1204925357601927947,7449151253567443761,12902685407213314827,1953187787424108720,12786021918979257103,3565221523527661329,1374463524503236939,17802150648392913739,4225351037368786715,8819371022318455598,2205131715789884307,13446116587184230883,4124374440601111452,3797461600546300383,10604602703044540718,1525774124527891257,6166293394516683797,7646537476405042063,3877091520317575762,2675141683405238751,10327240878028050690,16511640655921091931,3834361350167274034,5851039635240293779,10113048026020198805,85095955562190253,3787777237965812756,12505459002205487936,1256875205357820245,2708230055885363927,17967582634039647794,6182103335099274123,4846809206999026874,16361105009923433651,13446213102021606224,14643896068028904348,10032425452917398067,12919502810759009227,3861161800633300276,6461037866921855993,6038406078038008666,12946506095677625643,5828518089479248292,15641779655998255995,16369527133297516090,3700509166645121809,1361084473107538861,8871516340218547221,3339798571627131221,4221442082484737433,7366082841522834513,1969671230340700467,8338717287005116699,10922233403362356625,10597835982333254355,4148346704673780019,3718598875206096489,11111397030923834265,13446116585405276958,17551595971632548764,1023782434963688221,11177363858741932875,208295898926889529,302660385012649476,18084952010744094,2162260479816974340,4629775368646311940,4629751269427265540,4629751270427591680,13309014327198483456,4746851405195641916,289359454339204096,289359454401724480,14666871450732068928,1080304547987193923,3665977377259839532,18312445539659953632,2176013964979350540,2441986917288522466,14254091567224348195,14247407128116405444,343797623465709060,21430247404713152,1232608739955773004,17361863370613923355,7195625270010444735,3729246450771423667,17515429563791835952,17003027458359172011,16846614025666269795,3728860836680769072,17667658943787372067,4375751932874283805,4521348191492192526,1993952109049802943,2504528759878185167,5766060673127792557,17419007466418192131,3619801129285531916,15978500242221871627,146]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w8,w328,w0,w3,w11,w47,w133],[w58,w249,w8,w0,w3,w11,w57,w133],[w151,w58,w249,w8,w0,w3,w11,w47],[w151,w249,w8,w0,w3,w11,w73],[w109,w249,w8,w3,w11,w133],[w82,w249,w8,w0,w3,w11,w133],[w151,w249,w8,w0,w3,w11,w57],[w171,w8,w0,w3,w11,w47],[w8,w3,w19,w11,w47,w53,w137],[w8,w0,w3,w11,w33,w47,w53,w137],[w58,w8,w0,w3,w11,w47,w53,w137],[w8,w0,w3,w130,w11,w47,w53],[w8,w0,w19,w11,w33,w47,w53,w133],[w8,w0,w3,w193,w11,w47,w53,w133],[w28,w8,w0,w3,w11,w47,w53,w133],[w8,w19,w11,w33,w47,w53,w133],[w8,w3,w193,w19,w11,w47,w53,w133],[w28,w8,w3,w19,w11,w47,w53,w133],[w135,w8,w3,w19,w11,w47,w53],[w51,w8,w3,w19,w11,w47,w133],[w151,w8,w3,w19,w11,w47,w53],[w31,w8,w0,w3,w11,w47,w53,w133],[w151,w8,w0,w3,w11,w33,w47,w53],[w250,w8,w0,w3,w11,w33,w47,w53],[w8,w63,w0,w3,w11,w47,w53,w133],[w151,w58,w8,w0,w3,w11,w47,w53],[w8,w0,w3,w11,w329,w47,w133],[w8,w0,w3,w330,w11,w47,w133],[w8,w0,w174,w19,w11,w47,w133],[w8,w174,w19,w11,w47,w133],[w58,w8,w0,w174,w11,w47,w133],[w8,w0,w3,w11,w252,w47,w133],[w173,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w174,w11,w57,w133],[w102,w8,w0,w3,w174,w11,w133],[w151,w8,w0,w3,w174,w11,w47],[w8,w0,w3,w19,w11,w253,w47,w133],[w8,w3,w19,w11,w253,w47,w133],[w42,w8,w3,w11,w253,w47,w133],[w8,w0,w3,w11,w253,w56,w133],[w224,w8,w0,w3,w11,w253,w133],[w331,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w253,w73,w133],[w50,w8,w0,w3,w11,w253,w133],[w151,w8,w0,w3,w11,w253,w47],[w332,w8,w0,w3,w11,w253,w47],[w177,w8,w0,w19,w11,w33,w47,w133],[w177,w8,w0,w3,w193,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1241 [2608510904065343745,3747919640274280933,6438206946511862452,5328238072628331566,5598954226433966559,13372807834639869375,11036519147930586775,10932904941760502050,12552018023612015374,8174344561452187191,2086823720798533427,7147691106504913331,17805955163984343862,14936735380842158921,13824659403362658226,5167801131231930290,13024057447474822011,3661280919621710647,3358053220262382483,11762473797302500000,14666881257912781737,5419153387612271507,17954758772441526499,12944354413905136669,10309071810836117431,434143416618985164,153510384133479921,13969902576517119119,5596349520377415867,14161280689379386586,11739797703500888654,5594856440994237323,3760953124354466125,3776465187712177905,14181697720586801762,16099463704847106484,7785352330007609025,17781624208576532959,343619165276360812,2748161976576970786,12764926593780058929,3618839345913777976,2158098394293429810,433228612496399117,2536126176287548299,16212977221650944097,10039950234199389527,16767617345963286318,7851098722242608304,5787180713835414124,5546379961460771787,362486121651162988,16222288312176870965,4995427959469826386,12323064713986512166,1526185090706844341,5000140543346619406,13380569747342770448,1484803158532235801,2456407595797244338,3358362738341491867,4295171468829505974,1851754791904713490,4263953452192348593,4298387548949559730,11212621022391357919,15634729693420927755,13389729026573876891,13533844213796399545,3358503475745438409,12948888058741889809,4274963643696723552,217273370885987573,3761725764325330124,310860547353719269,16373752484858607019,4270451353083593648,4299577220565022245,13173555833224444676,7193065751984362211,4400429373519875901,14933110632276548047,1239367392948220891,1239504866244500379,5350534128171929371,1090751735869751210,3761821446936853195,6145082245652466635,3616982849556282148,2532655705410893343,1248273396030071283,17677285019626504963,3626208998120903334,2158773293303602994,2307257394916626750,1454730935601791525,5769468819908404513,1239367394421746436,15856635660707567135,1504729018331305180,1468720030812287822,10664996479377170932,12972166007364076340,6286559749178346170,2477531884468777185,4473497289562083809,1054375649530417459,6143768291605345701,5166725145319715892,14653781189587503029,15914502114321283388,12868954123397309738,11671675538401600704,2158390605229793167,17402176426241638750,1756575480]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w177,w28,w8,w0,w3,w11,w47,w133],[w177,w8,w19,w11,w33,w47,w133],[w177,w8,w3,w193,w19,w11,w47,w133],[w177,w28,w8,w3,w19,w11,w47,w133],[w135,w177,w8,w3,w19,w11,w47],[w177,w8,w3,w19,w11,w57,w133],[w177,w102,w8,w3,w19,w11,w133],[w151,w177,w8,w3,w19,w11,w47],[w177,w42,w8,w3,w11,w57,w133],[w333,w8,w0,w3,w11,w47,w133],[w177,w8,w0,w3,w11,w33,w56,w133],[w177,w58,w8,w0,w3,w11,w56,w133],[w177,w8,w0,w3,w152,w11,w133],[w177,w8,w0,w3,w11,w222,w133],[w177,w224,w8,w0,w3,w11,w33,w133],[w177,w58,w224,w8,w0,w3,w11,w133],[w177,w8,w0,w3,w11,w33,w57,w133],[w177,w102,w8,w0,w3,w11,w33,w133],[w151,w177,w8,w0,w3,w11,w33,w47],[w177,w8,w0,w3,w11,w33,w75,w133],[w177,w113,w8,w0,w3,w11,w33,w133],[w250,w177,w8,w0,w3,w11,w33,w47],[w180,w8,w0,w3,w11,w47,w133],[w177,w58,w8,w0,w3,w11,w57,w133],[w177,w102,w58,w8,w0,w3,w11,w133],[w151,w177,w58,w8,w0,w3,w11,w47],[w177,w79,w8,w0,w3,w11,w133],[w151,w177,w8,w0,w3,w11,w73],[w177,w8,w0,w3,w11,w55,w133],[w177,w109,w8,w3,w11,w133],[w177,w82,w8,w0,w3,w11,w133],[w151,w177,w8,w0,w3,w11,w57],[w177,w8,w0,w3,w114,w11,w133],[w176,w8,w0,w3,w11,w47],[w151,w8,w0,w3,w334,w11,w47],[w8,w3,w19,w11,w335,w47,w133],[w336,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w335,w47],[w129,w8,w3,w19,w11,w47,w137],[w129,w8,w0,w3,w11,w33,w47,w137],[w58,w129,w8,w0,w3,w11,w47,w137],[w129,w8,w0,w3,w130,w11,w47],[w129,w8,w19,w11,w33,w47,w133],[w151,w129,w8,w3,w19,w11,w47],[w31,w129,w8,w0,w3,w11,w47,w133],[w151,w129,w8,w0,w3,w11,w33,w47],[w250,w129,w8,w0,w3,w11,w33,w47],[w129,w8,w63,w0,w3,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1165 [7172886411846229426,13836553548947672140,13865540916931620692,13957469708539276068,17372602437346391236,4268161331276423073,2157681257737740767,16135867477948227534,16078732469950621649,3922105257970238177,3282879878503921843,16275789921421820421,10030469863128838759,16313899452114281187,7365081104471040816,3898866161703138147,3703802722455008782,16073802680323016288,1108783698693839329,1022711689559357032,3530878259138785713,3544580517542435633,18210501403580936351,1047947604084793117,14637605579815842271,3678927134741618604,14644787589927687426,10064608494745859019,1428170547677148831,1015014227918995732,4400453539960315789,250500323784462653,4904774452258223156,7147550247486177331,17428828387663862835,1504729070782460948,1374076386522805102,2158127959387091739,1733778186980498287,1006414823736537905,4282763945143492466,8006830913542108339,17406164038805725683,17429035140160659229,4449307920502332957,3503579426384923446,17317757009569898379,16136148910288370457,3583723872863517921,16275837386947046717,17317751382440119101,4842552689154715165,13453385014520849746,2158616062932585546,16076518735732663695,206951920924086786,13225800170605990980,1974319582215567761,3312539221702178587,16870056907194743376,6136074995025559232,8897872304024303538,8902362375671958217,3594221726754734815,4423612183933365747,1601675805539912499,8274081671009472995,4036033523960133425,8151006492430022671,1977950144311005617,12885678340538298847,206933781730161457,8592151031802722105,7498276788116259551,13771428096928215830,17051164458889461053,13616560595136722874,12684308860437509243,7635773692518921191,3312313773414604667,1013796867530263488,14674048881590596067,10063498476931037323,2200864712588765370,13460041829607848651,1220774067083922348,1115638500112331231,16077283600343021489,16103618000359014623,10050762833168676354,12868951518857980283,6065843148632594727,7365080845837804361,2532750551622701843,154846435253376995,5072235512510548820,5815461770898191411,8887121720114116379,5829822119547167611,5931972697625142597,2536128650457383651,11393985639062111072,3022919079849700089,17309032362023973689,85004355788992770,16136943995932837385,4804991479498580498,16498045344895224556,12626679633283178298,16131944418308840100,13371770996632976256,6124988960487450305,1359862718945084608,13767268703991346371,17364126380650992049,2964796682722874079,2466047019740731571,14642214708886962739,3702809955446682515,3819405286333873353,5849596013819538928,6807839769444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w151,w58,w129,w8,w0,w3,w11,w47],[w8,w19,w11,w33,w47,w137],[w8,w3,w134,w19,w11,w47],[w8,w3,w19,w11,w47,w57,w137],[w102,w8,w3,w19,w11,w47,w137],[w8,w3,w19,w130,w11,w47],[w8,w0,w3,w130,w33,w47],[w8,w0,w3,w11,w251,w47],[w8,w63,w0,w3,w11,w47,w137],[w58,w8,w0,w3,w130,w47],[w102,w8,w0,w3,w11,w73,w137],[w79,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w130,w11,w47,w73],[w8,w0,w3,w11,w55,w47,w137],[w50,w8,w0,w3,w11,w57,w137],[w50,w8,w0,w3,w130,w11,w47],[w109,w8,w3,w11,w47,w137],[w82,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w130,w11,w47,w57],[w8,w0,w3,w11,w47,w261],[w337,w0,w3,w11,w47,w137],[w8,w0,w3,w114,w11,w47,w137],[w8,w0,w3,w11,w262,w47],[w102,w8,w0,w3,w130,w11,w47],[w8,w0,w3,w130,w11,w47,w338],[w339,w8,w0,w3,w130,w11,w47],[w8,w0,w3,w11,w340,w47,w133],[w8,w0,w3,w11,w138,w133],[w31,w8,w0,w19,w11,w47,w133],[w8,w0,w3,w212,w11,w47,w133],[w8,w0,w3,w11,w155,w133],[w8,w0,w3,w193,w47,w57,w133],[w8,w215,w0,w3,w11,w47,w133],[w28,w8,w0,w3,w47,w57,w133],[w96,w28,w8,w0,w3,w47,w133],[w8,w0,w272,w19,w11,w47,w133],[w8,w3,w19,w11,w341,w47,w133],[w8,w3,w19,w11,w47,w266,w133],[w287,w8,w19,w11,w33,w47,w133],[w8,w3,w19,w11,w340,w47,w133],[w8,w3,w19,w11,w47,w138,w133],[w8,w3,w19,w11,w138,w133],[w8,w136,w3,w19,w11,w133],[w26,w8,w19,w11,w33,w47,w133],[w8,w19,w11,w33,w21,w47,w133],[w342,w8,w19,w11,w33,w47,w133],[w31,w8,w19,w11,w47,w133],[w8,w193,w19,w33,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1933 [194411406046671956,14480412763805119152,2315460583685791564,3310949665377231538,193702071066370657,194411395904565936,2462108909415084075,1093855938293473835,7364148684251336234,4476804692526984739,4495549252597852687,2501234107019714913,3617061641446566694,12817260139629682934,3900788534217455202,3460508558879695153,88129236561497635,13563773974655888,2656475076949377683,16090532461241305088,174236172450847169,16151899337809592352,2314885538905071648,16072544289395946203,16150739357639256592,11605207525391142384,2815557911679271647,15135789245012123680,63615553121681440,9502630407264326238,1007612108794097888,2315415366573154264,2314886295003865120,13249605642380910624,4835621001006525,7143010449186567083,3310902774412785718,4612989137010733217,4629775338417741854,288810158120529755,2390844531898347328,313921233666195492,2456999486967398432,1842448533461467241,1833221363429775616,154082413766194091,8773344099159944089,17007860251632068864,4615843129166057152,155948270190703852,6778515849484451904,17558182662452095744,3109210743767028013,1359840877006619107,12874431977254417086,16225081737961614098,13186595931959767041,5596370334761758194,2594148153240628660,2450699397153988658,1309978009791771104,16362662884613791987,8157441630699994546,6988937787161918897,3822979279154794719,3314002152389598171,7165160881777269538,16083106232448153367,2463792710978319138,8587083260833739270,17017742897662798592,17027525585589243584,12996099189382688992,16149945510280429253,16592563553453081664,15196960120620889714,11493518259333027458,7381653200755716039,7449766005697912828,2512774590091111930,12259557742811177652,3098585052060148406,3126026093909664001,16168312855767024305,4609337472323682,10455547857345380395,16405270601953509401,13331256507618267824,10455409113658596026,16084941501858157281,1024904477551958290,17956389562657346353,1414861469790089517,13093175410508272433,235325158148014661,1027911822944021002,14186003204253073482,7735853431584113886,2441041355536184411,4615708075989458976,2619787959530214464,11574304798157087232,4901222880776663050,2634870637112341606,2675811278031627278,16303781800868984419,2823526232450602773,17501677487609285886,3324797835383267954,12686586603132731872,10664470677195542018,4612442515713802720,301217962688373278,4803980364000682816,1019799389060997126,4629949189596645124,3334673778314716194,289360958178862114,6945064376005313092,3589900164729464368,2090866508689760286,16303633222341907746,12874423775780877376,7123400326637440442,16587634074216235805,2093665659917644240,217914533891658195,1010498135019381534,7268845257893479142,5045159837313458206,217036048023183462,7773790547840475842,3608194751094207062,2748004060612145458,16306511855493330606,16077853009750655568,13839036848059131426,16095342535191039524,3487516899130942560,1019421337416000048,7144149545591384335,3329957990120826422,16289957625915712050,159000604226840119,7521538477067203810,2823526233793270239,2964177100256501550,12839189048415158526,2175769078325736178,2157585897722306338,1018708669148357369,3180349676128707555,5828233160559567774,2512764504288322050,3180349594513059319,6048980873107268098,2958616642976555743,5704177462663515934,6126303053563101225,1131826286059791648,3310392566561965326,2368998007377080546,2690285828782959397,13043319478238577933,193660410420471041,1009378466349453392,17638699014142696962,16090320182829961773,86376869018993426,10660920678757315295,1019453861741638112,18357198863431253760,16285827704536395293,2315378240972513803,94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w28,w8,w19,w11,w33,w47,w133],[w28,w8,w19,w33,w47,w133],[w8,w197,w19,w11,w33,w47,w133],[w198,w8,w19,w11,w33,w47,w133],[w135,w8,w19,w11,w33,w47],[w8,w19,w11,w33,w47,w57,w133],[w102,w8,w19,w11,w33,w47,w133],[w151,w8,w19,w11,w33,w47],[w8,w19,w11,w33,w47,w75,w133],[w113,w8,w19,w11,w33,w47,w133],[w250,w8,w19,w11,w33,w47],[w8,w3,w19,w212,w11,w47,w133],[w8,w3,w19,w11,w47,w155,w133],[w8,w3,w19,w11,w155,w133],[w214,w8,w3,w19,w11,w133],[w8,w3,w193,w19,w47,w57,w133],[w8,w215,w3,w19,w11,w47,w133],[w8,w3,w19,w11,w47,w343,w133],[w28,w8,w3,w19,w47,w57,w133],[w96,w28,w8,w3,w19,w47,w133],[w8,w3,w19,w190,w11,w47,w133],[w8,w3,w19,w11,w344,w47,w133],[w8,w140,w3,w19,w11,w47],[w8,w3,w19,w164,w11,w47],[w135,w8,w3,w19,w11,w47,w57],[w8,w3,w19,w11,w345,w47,w133],[w8,w19,w11,w295,w47,w133],[w148,w8,w3,w19,w11,w47,w133],[w8,w3,w218,w11,w47,w57,w133],[w8,w3,w218,w11,w47,w133],[w260,w8,w3,w11,w47,w57,w133],[w151,w8,w3,w19,w11,w47,w57],[w273,w8,w3,w19,w11,w47,w57],[w8,w337,w3,w19,w11,w47,w133],[w8,w272,w19,w11,w47,w133],[w8,w269,w3,w19,w11,w47,w133],[w151,w102,w8,w3,w19,w11,w47],[w8,w147,w3,w19,w11,w47],[w8,w3,w141,w19,w11,w47],[w8,w3,w255,w11,w47,w57,w133],[w8,w3,w255,w11,w47,w133],[w42,w148,w8,w3,w11,w47,w133],[w42,w8,w337,w3,w11,w47,w133],[w8,w0,w3,w346,w11,w47,w133],[w8,w0,w3,w11,w347,w133],[w348,w8,w0,w3,w11,w47,w133],[w31,w8,w0,w3,w11,w47,w56,w133],[w8,w63,w0,w3,w11,w47,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1862 [16285264745996234162,3978792776969649,135671136882020437,207824130278752738,16070378341645028066,2429658873442971954,5787264197849345838,17459403720103188210,2670123371122057028,2171216477823182112,3390980786946683419,167198682583409074,3665743120028278962,17361906645393674019,3108947051852001522,3099039642568098347,147223656465637378,3099244686368320299,2457714280906219291,2355947903108784683,12694242930332852747,6109662720283398226,13668711842332225013,420254395703096621,2585237711272206379,6355387559587423712,12849860591242752588,12114357648416802,16163665537949348101,1017848711217016869,15789655650772595423,18140233223664173787,153160050669625196,63854334043103266,6146514219643635038,959917975156765407,1968319512546970405,5776751787345203936,13858227730087949023,12704900988437389401,3098763516901727729,203556917545554656,3315212461439590432,3311236582055477762,17158142627471745250,2450556477679932127,10949904420303932192,3665681744996074210,7363913491878389438,7075825718350971395,16285614550476351024,16315980850400071483,13903424150512468484,16293567018856087778,16339323536546128386,2175768597006261763,17446995675168376290,207731703001965110,2103286999501770722,16155221318149410403,135984429242975024,6128882868419366403,3323988242000842226,2318706067810485040,2751055480182943154,16346696872248828774,5630396942771954020,3590744517420048854,3590245427739767254,2103184200452742429,13527510047131184,6944598123454596707,4477461155984638720,1585515778548183775,1591567692205268528,16299620206032069414,17789783896136748595,2461514006052940045,2176001917815497267,63898265133654834,2680450104609677795,2531906049325306079,2315029557446632227,2176610828481987123,2306406096639632130,2315415495454629920,3683388373697700643,12891045847545033314,2175997704858708786,3993632628683362,17366443319272615425,3593925494787146471,4468101903596531936,6774170311669452415,2585121024759570434,2536125506863001568,7061753483449533232,1505986149934260258,3312346838830624241,2112859298124719636,6128895745871197795,16078468758995153126,16097397647145315889,17501610900914567728,3512775218692481537,7125630699161199462,6009300805211808562,7053590644750759270,17428987929881226739,17316613191108674605,12687816582055710699,12812743147492482565,3522023073373302205,6221694495510364208,2748992176408372581,63898127960072995,12104411847722526,16150806435912282210,436287313983792689,2162262244091436550,148058165667168742,136813549856883230,1382975703680559902,99117890011865875,1153781464436912131,14053679325698534899,3221071196827027641,12900755609564160512,9359043182645347080,201274341617451487,9406836047960132480,2932159065474024159,7746787891393298434,17474672475713494786,4818579687207993873,16081830085210049283,17758220008557520450,2535278048268202102,2336841326495195022,15361853293052439506,3840318744347333048,1014740522883986405,18179718102954367829,12777023380630084373,14173131431862147861,5988469953211882271,13050114167257805086,1971193114825676213,6581084728841034523,6201809929445774844,39745357882264353,15288235134462448404,4704380206575392023,144162470852706321,5384814427344208928,4629894919668000256,7364548735408247024,5023119054947943523,1383754848802378803,5192426461926145862,6582906146756903771,7224406175913501108,4568255608507446292,18124569827091570,6935731626085410356,10660637156950990944,337645424140172]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w8,w349,w0,w3,w11,w33,w47,w133],[w58,w8,w349,w0,w3,w11,w47,w133],[w58,w8,w0,w152,w11,w47,w133],[w8,w0,w3,w11,w256,w47,w133],[w8,w0,w3,w152,w11,w57,w133],[w350,w8,w0,w3,w11,w47,w133],[w257,w8,w0,w3,w11,w47,w133],[w8,w0,w351,w3,w11,w47,w133],[w224,w31,w8,w0,w3,w11,w47,w133],[w258,w8,w0,w3,w11,w47,w133],[w224,w8,w63,w0,w3,w11,w47,w133],[w224,w8,w0,w3,w11,w352,w133],[w82,w224,w8,w0,w3,w11,w57,w133],[w250,w8,w0,w3,w11,w21,w47],[w200,w8,w0,w3,w11,w33,w47,w133],[w8,w353,w3,w11,w33,w47,w133],[w8,w0,w3,w11,w33,w47,w268,w133],[w8,w0,w3,w11,w354,w133],[w355,w8,w0,w3,w11,w33,w47,w133],[w148,w8,w0,w3,w11,w33,w47,w133],[w109,w8,w3,w11,w33,w47,w133],[w82,w8,w0,w11,w33,w47,w133],[w8,w269,w0,w3,w11,w33,w47,w133],[w8,w0,w114,w11,w33,w47,w133],[w8,w147,w0,w3,w11,w33,w47],[w151,w8,w0,w3,w11,w47,w75],[w178,w8,w0,w3,w11,w33,w47,w133],[w106,w8,w3,w11,w33,w47,w133],[w250,w8,w0,w3,w11,w47,w75],[w8,w103,w0,w3,w11,w33,w47,w133],[w8,w270,w0,w3,w11,w33,w47],[w356,w8,w63,w0,w3,w11,w47,w133],[w8,w357,w63,w0,w3,w11,w47,w133],[w358,w8,w63,w0,w3,w11,w47,w133],[w151,w8,w63,w0,w3,w11,w47],[w151,w8,w0,w3,w11,w47,w352],[w58,w148,w8,w0,w3,w11,w47,w133],[w58,w109,w8,w3,w11,w47,w133],[w58,w8,w269,w0,w3,w11,w47,w133],[w58,w8,w147,w0,w3,w11,w47],[w151,w359,w8,w0,w3,w11,w47],[w151,w8,w0,w3,w11,w73,w57],[w151,w102,w8,w0,w3,w11,w73],[w8,w0,w3,w11,w360,w47,w133],[w8,w192,w0,w3,w11,w47,w133],[w151,w79,w8,w0,w3,w11,w47],[w8,w147,w0,w3,w11,w47,w73],[w280,w8,w0,w3,w11,w55,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1162 [1464948830327931216,3508505607562988337,795784885960762123,15807386140999200995,10498085060160303887,16074787145536877973,17622831010237495362,4851536052580210957,10513053000242003,2006903573243954260,13155259779598683921,3580840204926130996,2007227965238877003,5418751417181094623,3753021373144273119,987206634490081859,6064865091891441984,815624037762708193,10440281086351455313,1968271686566559780,16543289219770858351,14693874115092032,13453431945610665986,2537219443750133834,2608520165275801919,12369996470151234133,6178298712303554740,16119559489364269342,2181443363368208194,4784060513730826598,10677457559691309878,17351526018738848527,1012424490044416557,2512728562668508421,18216147147203605871,6031185308334492485,6009549386385777979,99135126143456563,16189146172476420358,770127299032915557,12351879176682212016,13033606074383592118,4755849222813518522,1107152271982210544,5912667075879604473,6724073643919486449,2157705872381358931,6009552210146758575,6704468224158422323,16072485405699883092,6243053832682481,14923527885723721474,2451246829296878270,14664529773308731459,3665649518827505120,2368928726363611145,1005743110299351810,6052973507602250617,1011345149207589938,3314352317567918134,3834204902426246579,18442767257742759435,5995758279862685536,3827499842132639157,2714263395129568557,364243200729201333,3665650821095313417,9646863787460037436,2309558117283717259,202699426790244877,5828834353702155403,4903861459619296080,4612847112423531520,289406886611221331,12684306285336178811,2441159163341260215,6431437411977150496,1203889457123501121,17657260318845710821,2318775143047230509,298385826673679323,144430922672950024,4619272960857539104,4620728420308168180,4842631421247338825,10633247842440061842,13021382100365441822,6753059702029616391,10417956588290248197,8904426433091478018,229693171826559266,2315768579316465219,12984922471678361664,5150280807182060218,6918008785219953715,18064689162790126519,10439174727871531277,239499593730305528,2608512967254079758,361096747461678080,13238243180150917406,10050802952441739196,2386662745237523323,16071008029700033320,1536484143410586450,720921505265]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w280,w8,w0,w3,w11,w47,w133],[w183,w8,w3,w11,w55,w47,w133],[w151,w8,w0,w3,w11,w55,w47],[w151,w8,w0,w3,w55,w47],[w281,w8,w0,w3,w11,w55,w47],[w8,w0,w3,w361,w11,w47,w133],[w151,w8,w0,w310,w3,w47],[w50,w109,w8,w3,w11,w57,w133],[w151,w50,w8,w0,w3,w11,w57],[w273,w50,w8,w0,w3,w11,w57],[w109,w8,w3,w46,w11,w57,w133],[w151,w148,w8,w0,w3,w11,w47],[w8,w3,w282,w11,w47,w57,w133],[w82,w8,w362,w3,w11,w47,w133],[w8,w3,w182,w11,w47,w57,w133],[w82,w109,w8,w3,w11,w47,w133],[w151,w109,w8,w3,w11,w47,w57],[w273,w109,w8,w3,w11,w47],[w8,w3,w182,w11,w47,w133],[w151,w109,w8,w3,w11,w47],[w273,w82,w8,w0,w3,w11,w47],[w8,w363,w0,w3,w11,w47,w133],[w259,w82,w8,w3,w11,w47,w133],[w260,w82,w8,w3,w11,w47,w133],[w151,w82,w8,w0,w3,w11,w47],[w8,w147,w0,w3,w11,w47,w57],[w151,w8,w337,w0,w3,w11,w47],[w96,w8,w147,w0,w3,w11,w47],[w151,w8,w0,w3,w114,w11,w47],[w8,w147,w0,w3,w274,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 380) (nx := stop_x_6) (decHints stop_P 1215 [3761422730478695445,12323112130873479903,6520394029993306810,5971514856746127843,1032398734945869620,6788704606932055382,5778995776073162549,131464211218156293,145274124153139796,11576696510857891888,648768064360296587,6164030109974213075,17427174653569841722,3590410200417350413,3499385215501357791,13050872758357590099,12330043605965428914,5932776924378739493,3098791287510393682,3747065396746994144,333336761229591313,4612816333631929920,10030044410684847104,4846788009907864459,7160973263013691456,6140395811474068307,8897761692915814627,12704901115704490715,196522456336629848,3339615614657619486,15785507312857592610,5828670627975148371,8909099953203688531,4996699633091105503,12917260667936515123,6159680871230816263,16615201730113511035,12778424430630409747,15121208343301334564,7013902553895544417,7062189706869821665,7220209341590476322,8407001430550131014,10749517678796812533,15052549845635239781,5994547107046412728,1016587757652613950,5828593954680295861,16096134803160912309,815488074702469970,3509767998677407329,8193467559541863691,5972753300467373326,6133475336080833973,15795666569024431483,13118799337497650139,3905577581797038941,2607007718802947894,7306359640610780469,3703702604105544667,12731871537708880742,3310393886659401937,17549703311543710592,17594984186002858792,816588822072742067,1968972097081422003,16412574951863914291,13642211607692295603,12818183204856381381,16084592304819746743,5900660220878470226,17535703562338324959,3595342562027338524,8118682480180147579,3651106985036032811,2464918610754330421,16504397539931681286,2693789422876696176,12370053804708938004,16091558627815875924,1465095623634106706,17657288929782813249,5773588394038976304,3311565354728050869,3823099465814816165,1968269898382992211,7301055391603557087,12889554119001392470,6106095159812001628,5899473628961572160,555034295105933067,14662448908634651422,9596598749513628283,13239029893613791152,12873468905223304108,5971626947922491063,12873457418810756605,65496305884127015,2179988786203884352,4612847112423766907,580032494586526547,12745222138958574219,16159050978895269447,10421576104306321588,4847192935137647802,2603647933745070851,1020261578439822210,2788441014425643776,17872711399017855083,2453799519147293]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 654 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w8,w0,w4,w3,w6,w11,w47,w133],[w8,w0,w4,w3,w11,w18,w47,w133],[w64,w8,w0,w4,w3,w11,w47,w133],[w15,w8,w0,w3,w11,w47,w133],[w8,w0,w97,w3,w11,w47,w133],[w17,w8,w0,w3,w11,w47,w133],[w364,w8,w0,w3,w11,w47,w133],[w8,w0,w4,w3,w11,w33,w47,w133],[w58,w8,w0,w4,w3,w11,w47,w133],[w8,w0,w4,w3,w11,w47,w57,w133],[w96,w8,w0,w4,w3,w11,w47,w133],[w8,w0,w3,w1,w11,w47,w133],[w8,w0,w3,w11,w365,w47,w133],[w8,w0,w366,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w367,w133],[w5,w8,w0,w3,w11,w33,w47,w133],[w58,w5,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w6,w11,w18,w47,w133],[w64,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w53,w133],[w129,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w137],[w8,w0,w6,w19,w11,w47,w133],[w8,w6,w19,w11,w47,w133],[w8,w0,w3,w6,w14,w11,w47,w133],[w20,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w23,w47,w133],[w48,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w56,w133],[w224,w8,w0,w3,w6,w11,w47,w133],[w58,w8,w0,w6,w11,w47,w133],[w8,w0,w6,w11,w47,w73,w133],[w8,w0,w3,w60,w6,w11,w47,w133],[w8,w0,w3,w60,w11,w47,w133],[w8,w0,w3,w6,w11,w21,w47,w133],[w8,w0,w3,w11,w21,w47,w133],[w22,w8,w0,w3,w6,w11,w47,w133],[w22,w8,w0,w3,w11,w47,w133],[w289,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w149,w6,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w111,w133],[w8,w0,w3,w11,w47,w111,w133],[w196,w8,w0,w3,w6,w11,w47,w133],[w196,w8,w0,w3,w11,w47,w133],[w202,w8,w0,w3,w6,w11,w47,w133],[w8,w0,w3,w6,w46,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w57,w133],[w96,w8,w0,w3,w6,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 3984 [12817541549924426017,4265525753054417081,1300995695303527187,16213252244818146062,13092263947108622849,16082955912973373680,4329561623033723536,2526846843989647708,1517730777474873811,1153802365137981454,2166427181617758238,13334581326956433631,3869178890205643315,1167614669905535246,2239893275830956558,3941312830685524248,1286690381430145345,16238577348678521179,6582874251928396096,2463766105386000865,16227314849167708387,2392275631663484465,2387806185883569682,3540710160910721555,2356194255706397490,16083217600216175115,4837486081638280592,296677103665955891,2595200402787075073,4846999373902783540,2306969058978051076,4773889273382322180,306249301623849026,2513360454051693572,2387210381930209537,16365538862629470961,3681694010016141568,14056069655782570209,6787420729501626641,3536229347986846181,1433183675799375347,16366963829699191011,135955784814240528,3545280762586800931,3683412117640065326,14043086707045622555,977827623946292012,12740877640787868479,2427637059820784416,1392456779933289227,2450153569743012629,987398966346930976,1399248058961311331,2535723480286019119,795748795331858452,4662451785132565282,6565697795898673934,4995653829939366667,2356018277640768283,4472937757298200155,2526839585299829219,3797431768967217379,63913641083352846,2176983592857722931,3320115161806889980,1167573803591656210,1378720937068769811,1022618257281049652,3761422558091804976,1327193114906660406,13479804214935949627,3148903111264910257,12912421730728549170,3617008641926148641,3389839092095005154,266242556060961583,806989521453657867,3472805281117453083,3941248499214129947,5842606538928239139,1238590097051441937,13915051628724763699,16366418738524926261,6138215342613535575,3730039549250445138,4330789329927107886,17357855615105588284,7720792375202683405,163735087291163395,1239634352814440712,298420804604047427,3761636275711393796,16158919998557922020,9224580610055290736,16159443504650650660,306315162468745281,3539326697930489924,11398978104718405918,2513886119359286834,4481142310917255603,12732274496492301882,792686676081838880,12803927257669391093,12826263982395031984,795746028777188544,803244037213195101,3509260894674559502,4542812834319436579,3607586441452849984,3612791125482081059,861015120473164612,1948680998989595147,6560407928806514868,801835028290056372,16145423218651489714,17934451079076105136,801837121484720311,5747147419719424017,1438121103515170941,1689146737029972912,8201609586688639936,2882421581851133975,2630665763429687307,17806679026400790530,7719213745837244641,3099316227233812704,15802484583446934512,3742556162605138960,1013556704983480084,1013397243280077083,1230879906450187027,17379288642498900242,16228461433503444950,13308386565637804208,1162492866808803384,2558626714005672225,1659641415802293010,3391466813264101648,5700320286184386064,2193001304206449439,1342317905587450609,12037903633431638323,18136327893969674514,4895660988541153617,7719555835767169256,2788768473616098994,2369208006612267627,8248102195789214239,2157984768696937249,1237129964646526880,9808319591671610231,3128631976944282481,3214283273344037409,1306496457492014770,3006628950387400255,11199082599844262507,2919016022779044461,7721097989874097003,7721464277641620891,1853713599057897138,7202205541436784418,17481604430291180299,13197687854260722547,13381999557800521001,2493757703118786041,6857976475476355227,3234977388184775157,7716344810813177935,12882213313622707704,17825077942346708662,11512039985737457541,15442682344320494469,11592132251221874678,18401631081120315060,17777595182129114996,1302582321897769092,7857544854681072610,4265950250854947595,12804544540430789435,3509569698524964448,12755741204870738790,17323976342635221424,12732716437876730381,1004335844417583145,12691708053252225914,13381236490136327091,12948468723235403475,4254559399193063702,9947874480145261323,12785456219760435563,11172143197245279734,4774960256780481588,4995730483322757304,4662126883967972411,11592021633345676123,803893294148556473,9385695206859343538,5151848653562695744,72532731404464352,193903351026462754,12732855592914702491,451503503869870646,16213031381832515588,1644018054806249760,16222285889274589851,11180075072072233394,12768567753116965656,1383646532240226064,8138286757938602766,17343683089290764907,9154431642068136733,11092457270321164601,16216935733861032449,12768323535232874929,13092263947105542432,12101465850776336112,1471393884846367283,15306965603483704797,13528198330912019533,12890671525838227531,17925607298745516208,4806817632519949332,805652525373628639,3593834070690119860,13560865459240167418,2158423456709593584,5711877204333819107,8146591580446438474,6995808818497155441,7016996765674479899,2158937358707679969,4746530890067151636,7255786842263873075,11463479749665894625,16105355392579400125,7027981997720644512,2394507880287594593,260927848933505792,595103305684880160,2161116493808407554,2310470720430997524,4252524446863080194,18019801372312031,4685995695214409140,4297264932784894018,18018813780970287,6576859523236246564,292175441603601124,19984998295667758,4629771061670592579,16086295677142844420,850485609889499649,828864689368861645,4746516621279162552,17343554708649759671,2159541146055871258,7719366026310234580,6341217863959887056,17870898824897937888,9828535299549432054,3508958674767138944,16176939207561645005,5899856799250025936,1796945068973596667,6274954603897626096,7719822731675961347,809275895709204704,12948529679726498271,8179575826539027379,4287491882641719611,17560483955492127664,4484178904081120117,266347757893726687,4293634620193895739,13812633644276404703,593089449707961091,2033183778693951490,2336005163820577595,12687691007355117371,8814071358980486447,2161639876131157819,17561803996119085765,17654175663882451920,17563316421879937811,18090871996257644549,1130680564173485631,247417571811323989,18424243328372505595,5787935840029152781,70926197528203184,612651108845793928,2374837299434944286,17296921752542842370,12988574887713177749,12652315528577171456,10448421521613058227,17562263804402786705,12763871904614953381,1349694168841138454,16074398417400040984,1396642581610107713,12626698022011666704,17553076626633200563,12731969829745022493,7814221105735119025,803353867473776822,16072808724770656434,17382499578249525313,13405927672995265370,7052474727330220800,12757341016282084279,1953262001741829905,1615691406360844193,1590722928783005206,12817638236359799222,465567404178251953,14163726735757417975,7107348909967636326,9384133490365315856,13430260768060793147,4256940695480908547,12781562345314039374,8519625168586322099,7183605291151199803,4556415477489800119,1280744107024703352,1385760826532804667,8087093709503144882,4281927120101138911,12770851815350842016,11635637950944319251,1252389080304109079,4299877033668243735,17562415307135869356,14429504747396882819,1591486181313215146,7785341717155227329,10448949342856748528,12779510097984425617,16857273235590550297,1418971504452951819,1155860445924188383,52337419218915808,2157226489287947316,49609970081595927,289360063666304687,2310593174393918272,2193499378153426946,7454708487794703217,5113609990200844188,1545261822281214834,8258589512580331969,382919346722906296,8337137585632928223,8122070092238778847,13898391025277929391,30160875377691385,2811381018635477255,17559781536474795524,76000582067861277,3747123465726658318,3919046486771634228,283131908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w102,w8,w0,w3,w6,w11,w47,w133],[w151,w8,w0,w3,w6,w11,w47],[w8,w0,w3,w11,w298,w47,w133],[w8,w0,w3,w368,w11,w47,w133],[w8,w0,w3,w11,w47,w369,w133],[w7,w8,w0,w3,w11,w23,w47,w133],[w7,w48,w8,w0,w3,w11,w47,w133],[w151,w7,w8,w0,w3,w11,w47],[w8,w0,w3,w303,w11,w47,w133],[w8,w0,w3,w11,w47,w304,w133],[w65,w0,w3,w11,w18,w47,w133],[w65,w8,w0,w3,w19,w11,w47,w133],[w65,w8,w3,w19,w11,w47,w133],[w42,w65,w8,w3,w11,w47,w133],[w151,w65,w8,w0,w3,w11,w47],[w64,w8,w0,w3,w11,w18,w47,w133],[w64,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w47,w53,w133],[w129,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w47,w137],[w8,w0,w3,w19,w11,w18,w47,w133],[w8,w3,w19,w11,w18,w47,w133],[w42,w8,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w23,w47,w133],[w48,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w16,w47,w133],[w24,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w47,w56,w133],[w224,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w33,w47,w133],[w58,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w21,w47,w133],[w25,w8,w0,w3,w11,w18,w47,w133],[w25,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w18,w47,w73,w133],[w50,w8,w0,w3,w11,w18,w47,w133],[w8,w0,w3,w46,w11,w18,w47,w133],[w8,w0,w3,w11,w18,w47,w57,w133],[w8,w0,w3,w18,w47,w57,w133],[w96,w8,w0,w3,w11,w18,w47,w133],[w96,w8,w0,w3,w18,w47,w133],[w102,w8,w0,w3,w11,w18,w47,w133],[w151,w8,w0,w3,w11,w18,w47],[w8,w0,w3,w11,w234,w18,w47,w133],[w8,w0,w3,w11,w18,w47,w92,w133],[w8,w0,w3,w11,w47,w92,w133],[w49,w8,w0,w3,w11,w18,w47,w133],[w49,w8,w0,w3,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 3873 [14347888631443694049,3546179034328302097,12831002118191969201,11177389879708877094,12817580103597846299,382825596077209585,4495119211791586097,17776454362320603536,7740419089305368349,2788408940993145634,2234597585608403819,2904818921253019821,13164627226872164971,2371825967703419686,7214203458292818173,16075877329255051218,17825774721350301265,17341943923792273224,1261289473751228554,13510831936213909776,1157795641825953793,16147658530852311890,578855525170020480,576865875108371969,220930725678423536,16171055728688269320,4674942022976799104,2167375876008773634,4773820004137184004,4702114339719496259,16159162029596082734,2159209956694556738,4776067699888227368,4901042599496018720,16226786666004612160,2167095718821369541,2441351295095499803,3322121106958194369,12289069306885445392,4842532887576249825,3680339282797871281,4694635461372762945,1009371561038319907,6980537700879217250,1170947062112853535,1450726432328654320,1239616072692535523,1157442713636512067,1225577301959122946,4787282452226066,7755801648507292450,3043919576238336715,15721548096500957346,2160039433693473979,12446414093995920136,189901112159644299,18240295147143892154,2319178844599619058,626698676066628219,9358499679951171707,16153004617643335696,2513123069868383730,16176050381395075120,2315096708997111849,1156879751032217056,1268591231670223806,221260301034590464,2337684939087274001,21128219735613457,1237937946616524849,4629751269384392928,4632376488788619744,3332668123378877504,16158918641618017093,4901046709981020229,19187637614498112,63646343777878276,3675539974341008880,16285069101609651716,76001409151086592,4908362711068378116,12709162554560087040,9358213952715219010,16150154761059048966,2309257955710638835,438556568712151264,1360134366970437676,16153037479850545120,72410813259924044,10150699469116132,4683815081795133444,1360227842745114688,289357393254432992,4629771077743140928,2660783239454540804,335551131822343856,16158985848996684814,4612321812195583136,13015408008409137664,13596438608580988085,8876102301522640056,12683266977544816820,1155929149965992197,13093096342631221135,7420731175884480581,16158918418668941243,1010795530729839424,4486341877548717937,4612812229750833216,4984992223474222144,16158918642812433499,339160079825895493,5024598302843486272,7417676251344842976,1374461874684389105,8086527529817414430,12744920933724073488,8165273751149162912,10037169730742325264,279506009101412538,5836725594897842199,16213306108896424247,12624419755650021104,3428104706589585693,3577000625941110674,4222849452416112403,12777270355819584529,1995426872408347019,8727401862435548942,1106796077358613953,4329017941157069338,17796134315192189624,1761374875484806952,1669559057917395912,4340512322328059691,17708454893923871580,7720792375209843907,17708938591944819080,72577791645522147,6133346099346824206,14095477737400720416,10214463606319598037,16072986602816658562,16078124576787881617,8158784356418265249,1226601727688968215,2720790465798850662,3214774639620227074,17492790383588675247,8727404355719736522,36304705814587400,9231959250032130178,16069616792673378432,8799457103211472545,11105297135553462173,6178662433505999696,17671458492198617216,9238302434091196267,1009019738253699200,2378270613746618504,1423170543795966389,2167040734354479104,2344161953663271872,16091376938531192968,1178817752618435249,79023391544938321,1010691275606968328,1538895227157283132,4616213075920794715,5787778631970600629,3699342117603238224,2676058703482065713,4347037989507241067,77933728057000028,1027172952239374599,3942131073669062699,7137649125251784027,5859537923180871734,5958507894773495131,208815078762107166,7363967399188370693,1680183250929857363,1214863987818350597,1301823210561323093,6565625727976997239,15896927190831392177,1989988899425169749,7195868635561925387,1395056901178514486,2531477492975360814,1013433109253864979,3556789209631102743,1384631832908601107,1240374856184499982,106711933843936192,11177353808342545680,18068181204975555347,12779823829807534523,3616692441569893909,15857467998003401629,13768403066498960369,7722023217581178653,13847176878950993923,94587846254374669,5827934947537453614,12835276633409455360,12144247131131729,1188956627584155909,16145493704480657488,4674783753501937105,2162534107326712645,4634980131410075733,16086300471402898720,6182747448450779281,17690288893745778955,9494115029519063048,6179465718851903493,583023744986220552,15352779996065977288,105010017677116697,1010223349754772540,13067089723720831455,17358429874755733584,601725190305437740,16179208095809897864,646307437624822560,825619647777243144,12734139063401972567,9259556206471155184,7574483667156700165,8585538870304640,13231820945599885397,576602571869816832,13555254370689691144,1689096219998062592,11319537230015919895,389391141303255682,7449432401736860933,8536402788006092599,296997672089820053,16091652212383300638,14938775550435594449,347304099872583991,9358776898127215630,5827940527338890017,15122827177727469297,732436407604338454,1233424508681978128,16145535538185847616,12683265822968254482,8073633648744868610,6158629564132865303,6180378804996890977,5787158892293086657,1015385863121555470,6399515382974988533,8526639364591471413,1135669431390908897,3319254339545466126,1015299421060429079,13790437775896875367,1662216808371969812,16528599267237022705,6509221375030752785,5987366636722525199,16087125110796536763,7023194075553224112,6557530256832933217,4617366116989460496,235102069290349632,7714085623964893550,12683266188019298528,73747613756959490,8078914437322432798,6949079698515238401,135496533167510975,433136129225457686,7714085831714086401,17357155950872439595,5837034682292691432,16193626156964065591,1009089441066400784,6126304049543336417,17388735802900545761,14121600308919423932,14448357102923589056,722740739104961989,11532260625575429066,14595986080624675408,14687685068291311043,3317530442365525027,14919231355492601682,6471400876059286019,4476000656612455850,9867669227210596773,1238828417623650785,17963765969231683056,16244778187082747848,8188686591328121168,1576786625864401175,1518744043528450865,7013643768407422325,7934768444096663905,16505154290579735013,17667869236537712400,6332588452310212416,3319254339545466199,8602281107239802135,7750438494957868961,7067105177024684385,5865395241575586931,1106294385610483554,6390853341267715604,517176603460357370,15064665025935811176,1544840748784877945,8143567782046404622,18022827261383129841,16212324747501220319,16103115109935989215,17992126073790338769,1004477631431781917,18021710927760789403,1373711553010847261,7917855302258746210,8503044291636158711,1670290451651010663,8797519574507920911,1624657120646797217,17732394388798117398,8508075813352034272,1517619482654269206,12227518527225927286,1713129566117370]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w313,w8,w0,w3,w11,w18,w47,w133],[w161,w8,w0,w3,w11,w18,w47],[w8,w315,w3,w11,w47,w133],[w8,w0,w3,w162,w11,w47,w133],[w8,w0,w162,w11,w47,w133],[w8,w0,w3,w11,w47,w239,w133],[w127,w64,w0,w3,w11,w47,w133],[w127,w8,w0,w3,w19,w11,w47,w133],[w127,w8,w3,w19,w11,w47,w133],[w127,w42,w8,w3,w11,w47,w133],[w127,w8,w0,w3,w11,w23,w47,w133],[w127,w48,w8,w0,w3,w11,w47,w133],[w127,w8,w0,w3,w11,w33,w47,w133],[w127,w58,w8,w0,w3,w11,w47,w133],[w151,w127,w8,w0,w3,w11,w47],[w8,w0,w3,w61,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w194,w133],[w64,w8,w0,w3,w11,w194,w133],[w8,w0,w3,w11,w47,w194,w133],[w8,w0,w3,w11,w194,w133],[w370,w8,w0,w3,w11,w47,w133],[w64,w8,w195,w0,w3,w11,w47,w133],[w64,w8,w195,w0,w3,w11,w133],[w8,w195,w0,w3,w11,w133],[w319,w64,w8,w0,w3,w11,w47],[w64,w8,w0,w3,w11,w47,w53,w133],[w64,w129,w8,w0,w3,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w137],[w64,w8,w0,w3,w19,w11,w47,w133],[w64,w8,w3,w19,w11,w47,w133],[w42,w64,w8,w3,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w56,w133],[w224,w64,w8,w0,w3,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w73,w133],[w50,w64,w8,w0,w3,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w57,w133],[w64,w8,w0,w3,w47,w57,w133],[w96,w64,w8,w0,w3,w47,w133],[w102,w64,w8,w0,w3,w11,w47,w133],[w151,w64,w8,w0,w3,w11,w47],[w8,w244,w3,w11,w47,w133],[w8,w0,w3,w168,w11,w47,w133],[w8,w0,w168,w11,w47,w133],[w8,w0,w3,w11,w246,w47,w133],[w8,w0,w3,w246,w47,w133],[w326,w8,w0,w3,w11,w47,w133],[w326,w8,w0,w3,w47,w133],[w249,w8,w3,w19,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 3931 [1680125579600236305,16249006543395098997,10777979298336821584,5809385216507452949,14108721705239796019,6180003274430495877,11944612998511061052,13425998135315068988,13957182307436503778,14205411727020688835,9960937890162418629,13969975286609118597,2158679607057174410,9087689735120301005,12759596757468180895,11759201796385479451,17158135258747187643,2017082607101219603,8589396050800491983,16365832533330419507,2283344506924310034,135390907458421681,17428925133296352251,17428925134439055282,2044385685550529284,94632452021149473,17364473754657948129,18088702478203728054,2376510481168838673,8338145540197530501,1175685946674970673,142708427874897840,16265624930414736097,18010421695104531362,16077516139507330845,18093825163356216817,8204878052219543547,16139519467933334295,12799787594153634736,206987543848680991,5701015146647952913,16226519989033643509,1272470004022997282,12745082560960273943,1302121238623729852,4736402076680108800,4747088340832682075,4612816328796144304,288305161200206848,2162853919707967040,306319558699139076,16290418372546461760,2455061112121457424,221019507235427121,16213258267181256225,6925990964121100544,7052924405539410177,16190721794724229040,18092070072371395361,7138701479750676400,17379816220696375852,2508417044714688557,84507398822174988,1165309448720310779,3975490764255262,3314937402002571999,3314569039944486998,206885185936293984,9236303260518801415,16139512526809014753,423761780582454513,12961782009317499152,76562362400772367,1156879875585347854,1130421179724600032,1022614258715767024,12831282133113924417,7728514593066325265,1243909556536619283,1157813325055005716,12709687378895200736,3534839448747554415,67305436372222222,4621451967427969282,2162010730650468608,16145687436201038865,2365047304235300129,369858463532805893,1968639145272152088,95385184385544784,1010216848446204686,12682424683115110422,17344785242372312591,144358202253006300,3108963364222399749,7124712615276708866,16153075218162769936,12155430875612319670,13813349688640850848,13666776761414748943,5910607985835635167,3029321672630935034,12158129699861341693,11893457659031763659,18090687834816819360,10017500954588049453,5803741009649826683,661748061274069840,207108674559672862,17501035433649110217,3468581779037794349,18302828656201031712,580404760762253834,16145510762170490882,220722497040154691,1216218387309449968,6575501933152378480,8504025374976066996,64226891384753668,12610152281040502848,4674813052680093770,17295031112533295328,12971756906824860882,2193378226521261493,3332668123378625284,296679024275862619,306319558636405824,103584372482124558,8507711125808312689,17366212172820083376,12786100941728256301,243778641762377493,221484591631097878,8520252024136271714,220681561482457344,3126589205592935727,12858536045960889009,9087988858774466566,3310902320853331712,16100700655180589921,6582855903873447954,3110591043802461616,17326157768032285664,17297221017824063651,5120044201071553490,4755871584948863810,4630336210830586336,12700680089224741905,1446469120064488450,4630826599778878180,8142794000450207808,4800574283197714480,72090650805285344,504757064662516449,1009932401139138624,5697861739494773780,11457290424285151968,1009954224722989810,289438740504645124,293087885446491632,4629747713135477790,292473249858454545,7944354141806013188,1239620471499015168,1697575718206124819,2176558107572775680,3479878758989574576,5409424444408660811,17295150642565747456,4768731497609835053,288301037025305311,2162854022277431360,4612321812195583068,18303437086876779008,12970980428780728365,2206941801961506229,313921233664098308,17295074010639491136,8038975850939617638,234522630843077049,12959967680907003671,17861670783383480500,4675025590158459437,4691302814782146305,3679463373008027947,16113930014523725679,16083217873229681312,4689392055398645424,12975156474489864560,16095327884062946322,3110772042309179682,2315179005649297500,12876073978399752880,16074104818382331762,13164584809881665826,12876072889893130930,1347334814672531730,3103739772668674091,3099233192331358944,3126111611706747655,2341919165514459904,206884168580215554,2368967278009131019,14355709914652162,4565484382441316387,12686651295191118095,13670031119645672450,13836320295773670837,288650051551682311,16150052164015424176,216744673664839152,9308359968691192334,146382390227317216,12880542208194776096,3171311358208507325,3098637269675287263,946564067056005856,16202810363740037855,2643050249803662001,4637301621070644660,4612328133725602094,17371191964011086336,5188222297965891885,80506439028383810,16158919878276825569,4612833006359674945,2536113403005764672,3537319891153498290,6561199523511337283,16238588357979255347,12758046893923376567,16454845806516705045,2534952305907995312,1383413243309200147,16430276320785969472,12732277794549273264,3535909406790324512,1563090685335385523,17391516463681100606,2320057887907468077,295883008787881986,180145879410570766,1663921805123928562,1216213026169815735,18823915019657232,4625256409427149828,3310167721736674832,3607453687682957427,221484599562207776,1157672090660242224,590779764710694926,12898439478905079086,8074884726462091524,16153129220636259568,6575508018750488929,72128271492525559,11758319051209568257,5725248316837725248,16073477030964912251,1130648701342793490,8142912875689815536,104339672411281169,1158320042328061447,531819571751883121,434653297676517398,4901934440799165959,1154062814923737856,5116122467219538660,4630545120507215918,12700679943195018244,16434782931488343042,1657676524847111681,1217221021375992862,6773698617375982256,724519889443791857,1441170632600518926,18648020809944580,311361850822295624,16158985848996684814,10172700291122624,5849596336961495044,4837674831800177375,16864324757674548059,5022739738625572929,20885081704760320,13482564639450534705,2031487583894319379,3665678781788533937,11759375487672906171,3797462281184654138,1382937405255821899,9489526113898806041,10606280291778636049,3665678527984515515,13957555277976940831,11088727680759214609,16071970001612901147,12186232312812482882,1986723911354102697,10560956736654749707,1959544412675190834,3680253727483729075,1241781539284564753,6065771543367760435,4818600286395380913,11759375486347506102,3797461941882237754,1382937384049420875,13527425401954311089,13417086615861429521,3796996478108742427,16366418738524795665,16094410544071783601,17664740815104990018,17416497477823308845,6044774988407759917,18060924570317295179,5427368637343921197,3313001708829683787,12759596174998417941,11759201796385516827,5409477220983583163,2176561558814135059,12917781661492633517,12514716885844307441,5971678870876408627,3757145600647507510,4612847119888557060,9224580610054729952,2162910072201675812,12701014273062318084,1455792978668028930,3315825815604966404,5139415638233858052,16068914134212948192,3463473739306387538,5417959191966048272,86431050757047472,12689932844853821883,135957574778221316,3675837659325595699,2179516678486041388,3310741875109077890,2679072518474761141,2535559826056872419,13335936648084661004,5634780677854535217,11264310927531565868,3310286339507952411,813523411461077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w249,w8,w0,w3,w11,w33,w47,w133],[w58,w249,w8,w0,w3,w11,w47,w133],[w249,w8,w0,w3,w11,w73,w133],[w249,w8,w0,w3,w11,w57,w133],[w151,w249,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w47,w53,w137],[w8,w0,w3,w19,w11,w47,w53,w133],[w8,w3,w19,w11,w47,w53,w133],[w42,w8,w3,w11,w47,w53,w133],[w8,w0,w3,w11,w23,w47,w53,w133],[w48,w8,w0,w3,w11,w47,w53,w133],[w8,w0,w3,w11,w33,w47,w53,w133],[w58,w8,w0,w3,w11,w47,w53,w133],[w371,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w372,w11,w47,w133],[w51,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w47,w53],[w8,w0,w3,w174,w11,w47,w133],[w8,w0,w3,w11,w253,w47,w133],[w8,w0,w3,w373,w11,w47,w133],[w177,w8,w0,w3,w19,w11,w47,w133],[w177,w8,w3,w19,w11,w47,w133],[w177,w42,w8,w3,w11,w47,w133],[w177,w8,w0,w3,w11,w23,w47,w133],[w177,w48,w8,w0,w3,w11,w47,w133],[w177,w8,w0,w3,w11,w56,w133],[w177,w224,w8,w0,w3,w11,w133],[w177,w8,w0,w3,w11,w33,w47,w133],[w177,w58,w8,w0,w3,w11,w47,w133],[w177,w8,w0,w3,w11,w73,w133],[w177,w50,w8,w0,w3,w11,w133],[w177,w8,w0,w3,w11,w57,w133],[w177,w102,w8,w0,w3,w11,w133],[w151,w177,w8,w0,w3,w11,w47],[w8,w0,w3,w334,w11,w47,w133],[w8,w0,w3,w11,w335,w47,w133],[w374,w8,w0,w3,w11,w47,w133],[w129,w8,w0,w3,w11,w47,w137],[w129,w8,w3,w19,w11,w47,w133],[w129,w8,w0,w3,w11,w33,w47,w133],[w58,w129,w8,w0,w3,w11,w47,w133],[w151,w129,w8,w0,w3,w11,w47],[w8,w3,w19,w11,w47,w137],[w8,w0,w3,w11,w33,w47,w137],[w58,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w11,w47,w73,w137],[w50,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w46,w11,w47,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 4234 [843068067045100571,12700959137930990107,13093140547416105392,5990963935052836865,2500090437234065843,1016631317929984027,12807202558520839372,1006866304259527441,17983350159775308556,445277748858713389,1005201801568726515,235217586998555420,1384014334001017269,1948948068339649676,1022799208514450329,3665660833515549593,3310341105710641340,4818659959881009940,3107963246372723548,13898593067209867698,13334047960340312312,3311006760863396065,2529671807618888022,16076473222727020985,1986335596014861890,13336056914465469211,13337244757430866291,3580673111625398577,13338417324877230385,12906074593186881073,5409836023438768532,3797611105135932215,4818627498293179211,12919502433559464760,12913873363652248756,8150133313295921972,12904962984847177495,3544672320107705108,16390338433598567601,12998196785715212721,3331154671086036833,8819371029351606859,7755931257735385651,16835363378928597411,3619395166376894001,3941392548189041850,11112987082202413714,3314441379165502762,13448739344605946629,13460041825312678716,13714269253948717736,3696063538696762548,17957367801549348762,13358485165085124141,13127413582943623735,3312049947664263649,1662441916200873158,3105036344012546322,16260962837553084945,2167130276371685797,1238827520125776179,2369774262649295075,7069514717300319009,3328567902519615250,16378235262449103378,2450301722481263520,7147612947107245072,13921404362039610097,1640184800764182066,14321924496459307790,3945476995497027126,5129022968964549515,3705352202994455267,7779406739433419487,17922275667486830854,2739001302252222253,1013993910166422305,16243388107142790674,12805055014591971618,16478970222075719188,81382577407756017,1374496248302867249,2747674273715012067,1449658180279091985,1023639704875306545,12746052343823602490,5121440782767823665,1216837426269459203,3762389440858566963,1407079202503680526,14737798819021406756,17783697738733177883,1641212912853644845,17417321573547451155,12803929501623872662,3919142324411892993,12928727667187273744,14757234450465945780,3537981814816703008,4856623887511285523,10055184559404180737,1016560190850077939,12732814419861267167,6055970074619778801,2470445176038845524,1302405685573791252,1156894533486646977,18307152354049404435,1202936852909222922,13171373117365336638,4746865561908717752,2166301859306864896,3757128264079114500,16150721988571431972,4899988825981584416,2604211088800089088,306319558636012548,2391746894934237504,1662145892094701857,1234385562623815187,6692743968258515328,16114971992785019166,12157662775531493232,10063498476353272459,2934811089234604266,13442023031977851531,13442023032465558440,17633689170359925416,10053992291129584774,2863119149969406843,8277454036697270923,10338902143380469948,13310309227748337588,12158183009388821256,1746008225926037018,13520617225059378099,16117528943135927457,1372227535083671682,1203271488102282162,17344400906127466763,809266102104299565,4262707559078234939,4281809582096089823,1156056976946606871,9508650082942594551,11646735206137703084,1277633959233827553,13410517022437749125,3310576932101480219,15862017782118159768,1982392052925460755,5945560002140049178,1574058609124499282,8439204807912096479,3313051464217194766,16087125122893223416,7719331250512069312,18542443609825541,296696688167371016,4846506534932332587,1009420124285714498,306249301623849026,301987797146853440,5116159849071387776,1383731277638680800,8277346807270597410,17303414584560984351,3472523871872186413,3680339407872594737,9291457177269244209,1814373483057049827,3716278050839541275,4183339048100575006,14034256649415357238,1739167578628566522,1766219383973486130,3209662922562219052,1352119477196689602,3687342816711748667,3184375387898262209,12410593659979018465,4290587680194716588,17357833034893176307,10583234464111866752,11037745892221215543,1361117527307500227,2369364072787488274,135390432718614785,3188011979102401041,13914649205629067233,16073711263099325978,1490989574418996114,1531805181077107486,2396783289863181332,3545198304821523051,1396594394104271635,3534823291624567651,3311008031970309299,4692245255484944841,1455016568874381931,1949549776030868146,3328457229227602867,2175535699469742385,2381895194281994255,16260296980098519827,1373056286913139489,16226717058956603697,3680306286390612272,16076682086180840209,8292158466675646098,16225960450813800723,3311237683755421232,1373933447330980280,1373949261365055793,16227333549289677535,1374021142778536246,11736128970554290481,12914275011131208113,795766806268131508,14699767141029841698,14753806403695554037,2071938180322610182,16126488785479015372,3579425234156700050,12410541982979645233,4300001929558200123,16117338727673683771,11736212844467664290,13304442038561456439,5880062796124918696,2597181986891122881,4623156886133214092,10097829630070801493,14956193989110841604,4579993074900644796,14466046650504416049,16802361533648126392,1057285952951722719,11736289069586096863,4257936993693670172,8512215739340386599,4264371879472039777,7022830454916463383,12401442328713761207,7025885998976426299,11795175553935096673,15721487640188111675,7040461724233411659,16222268434177646954,1014169865295958304,1238825467905118995,3539320319031243063,1273446752549301779,4234433424341013267,12770673123740826507,3312135231220290740,74152674810753352,1702776399891751286,8534733711411582766,10583284826354317153,8534709839888310040,15426535934043623265,7195242434366418419,16234256521342351207,12876600206850651312,3534816502197154516,16213487902354628894,3679776328532235008,8205896839385526577,1014275369795268915,3544668367625335059,13415644623135513390,12945800215116953779,13414170170472696620,10073330510707010742,10037132312372291770,11730657446102350475,9430435138215129359,13799838089912954038,14676310669595970220,12158254086768798906,5451939337275681419,1221796078166274319,16117442673355225995,16103618593064404386,12889156498318933666,10480079824979802034,8174345108620454171,4128456676132065715,3545213835288883483,16400195642812112433,10606084571634678160,7363440995814224536,3543828999158975283,8503208513484452115,3565218615788795409,1374524872140468555,2050037313487286803,12889111262539961827,1024115793395410487,7257003486236091723,3941346929682353712,3757145600379067952,4612847119888557060,298403075717352192,1238560748412617524,16429201826638901315,18542439017231410,19144972465078340,8728859067606568468,1239247544539883795,4546686402819205395,4472934375563038996,1374461669466673379,16112387290194711267,18028211805387045810,3722569323627793197,3328778111124972396,2175254248111943730,13339467601096618544,10533340468546182705,2177968565896004323,3580847529756047665,7789870827291217150,382841911601311922,1953155289997205507,2016255771875017248,5480311967734025243,1374074789632613147,11592013833311951763,7363599655060240786,12185665240088448499,16074249796099310403,1004640340693349058,1961760974505057066,6062039378076677228,16266561233973091141,12804595462148569280,3311006762145996689,12225225298926969660,11033311014756235659,2532046958872930483,16103468369962544633,17525963159284365490,13419191596487518514,3674571017795832744,16110188625025758027,8877607738069192898,2446066020383662971,3204625538059378930,11181860405181885483,5489310368954786024,16294571154413920754,3030687318738641138,14041989582860698335,2937155284858958518,14703444376579911874,12754241608433216290,7124637620598732530,12741282445101235404,2500108171164265970,946512534476861984,3099233154385191122,3102455341928067627,3310902201662767330,12714419323166270108,1020842529307759282,3103027568524880672,17488076772322558687,63660808456024224,2171491564699808433,6049093159037840171,3312608817568723499,3108062136247487702,3292935208628789938,2500108171161546814,14041989442886086686,2383014578098995756,8149143341560371058,2243371539801530777,2491073757651803938,3108243379272098422,8543858533183136034,10571767105001283478,2243632838660244191,17976437054372717236,2369228622831673921,3310448579597906226,10511985431668658957,2167108908641039146,2531904876786622947,2419034098475344675,12768018501729378834,10529753178787622386,72867934392890138,77321085100568593,1288875224298885920,10583476854667215763,10448653686158692400,5365697025380866,39614328841]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w8,w0,w3,w11,w47,w57,w137],[w96,w8,w0,w3,w11,w47,w137],[w102,w8,w0,w3,w11,w47,w137],[w8,w0,w3,w130,w11,w47],[w26,w8,w0,w3,w11,w47,w133],[w8,w0,w19,w11,w33,w47,w133],[w8,w0,w3,w193,w11,w47,w133],[w28,w8,w0,w3,w11,w47,w133],[w198,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w19,w11,w47,w57,w133],[w96,w8,w0,w3,w19,w11,w47,w133],[w287,w8,w3,w19,w11,w47,w133],[w26,w8,w3,w19,w11,w47,w133],[w8,w19,w11,w33,w47,w133],[w8,w3,w193,w19,w11,w47,w133],[w28,w8,w3,w19,w11,w47,w133],[w8,w3,w197,w19,w11,w47,w133],[w198,w8,w3,w19,w11,w47,w133],[w135,w8,w3,w19,w11,w47],[w8,w3,w19,w46,w11,w47,w133],[w8,w3,w19,w11,w47,w57,w133],[w96,w8,w3,w19,w11,w47,w133],[w102,w8,w3,w19,w11,w47,w133],[w151,w8,w3,w19,w11,w47],[w42,w8,w3,w11,w47,w57,w133],[w96,w42,w8,w3,w11,w47,w133],[w29,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w23,w33,w47,w133],[w30,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w23,w47,w57,w133],[w91,w8,w0,w3,w11,w47,w133],[w8,w99,w0,w3,w11,w47,w133],[w8,w0,w3,w375,w11,w47,w133],[w8,w0,w3,w11,w47,w54,w133],[w48,w8,w0,w3,w11,w47,w57,w133],[w8,w0,w3,w11,w33,w47,w56,w133],[w58,w8,w0,w3,w11,w47,w56,w133],[w8,w0,w3,w11,w56,w57,w133],[w8,w349,w0,w3,w11,w47,w133],[w8,w0,w3,w152,w11,w47,w133],[w8,w0,w3,w11,w222,w47,w133],[w8,w306,w0,w3,w11,w47,w133],[w224,w8,w0,w3,w11,w33,w47,w133],[w58,w224,w8,w0,w3,w11,w47,w133],[w224,w8,w0,w3,w11,w57,w133],[w8,w0,w3,w11,w33,w21,w47,w133],[w342,w8,w0,w3,w11,w33,w47,w133],[w31,w8,w0,w3,w11,w47,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 4045 [8174791398603715297,13022851089862366993,7017012570954266132,2411232788406671121,3125886531763937526,7073779722876313886,3103510884494832231,3124704236871428961,1656219321735314475,3109292637078105462,15194989794057153319,11598493878183865095,144871836793049776,3107521893745473041,104339260445942059,12123997395345707,73797047574990870,5261349450068011,1373056245357543467,3312717634458559246,1806806803714478989,3682206028282345138,10512279022671040913,1216837296938823155,17956618261090210099,3106941814938655789,10462630053533315761,3814667021497842323,513389862170134303,16070848537211035400,16100929843435271714,55935192493984946,894816328375252400,16069015191636937835,203470191971994818,14784737847037422443,2531776353353412080,2309834042609903662,16306181726536595230,1576871533701423744,2526864787378115039,16292935057959112494,967756389804290079,795765847037271307,53056980857445378,10583448326533796575,2306603803091272113,15037556539406012592,6704466901473481253,2500108160217428178,153124726797959712,15135226921587182443,17301437512264569381,4539821985681449651,4763722097396601387,16347822834450690274,3477035227124220192,4675373207307449055,2470262063585567296,13997790329462473764,2604222043882925633,4909560083326902018,1018972598459835394,2624228875946837171,4774945904088243972,1216603216379265572,3522501975543546594,16091464995260773090,1670258983424778129,784284886292992735,3310231685408247778,2525995534421795678,16299125246510639150,2177234306143019575,2175256084411986658,16587620433426506290,5411972374529971760,17357929529649476064,3462760560220857024,3508975044210209027,3480770093152873968,7065640263138293518,216449920057482802,9678108312453603,63646343777878278,3675539974342454768,3891708422292377092,289362900562282083,1010004647273095259,4620187846830993412,3611890259885490944,16347853514671702754,1020314763241983527,17450360601687371299,3175813091145474628,16347835899211559187,5047957072755818025,6784306574574893026,16347818295403668191,3306450481794919931,17462129083368220686,3312092918843892393,17501714872813380546,7935837468847435309,11398036585454909027,3314560329238666589,17500818826682368080,8277551441253687040,16080961956357942770,17500715201941648578,13836450995840611794,17714331749035595216,3110716366938533677,644822924268139231,3310154251074400991,933053315231449263,3098721932024463583,17234699504325894187,2013110004568957634,2547117587882258656,424043023281561646,17500739803768091359,2378990433519812095,14331019034624927758,148058053399297569,1018588543443663074,4463315947489013288,2895287631836406336,16070299176690410738,2551621191804599586,3311257191681716014,4464483272852759119,9089793620646424656,16297444049130761599,2179217611263434515,2297503410999669474,12547910373979733488,4098893716228551203,2531586912202928354,4320656436769939326,3324551673022655990,16374563803811476191,3513529255053894433,11546652351501206242,1008348421711606322,16080985594461549196,6281944422874479009,16080989460572377823,3610517703172761586,3148084254260474418,17356906159163437059,12682667881125691453,937838398679494146,16374527507123013634,144693545117359617,7620213025954202398,3473083480793220659,3198550990864077535,3102421451274611702,339091283314655967,3502780205188984304,17501160028126978204,1095224648570970173,4467293612337591100,126404113899860737,3459624379223061404,3665966646583476270,3548258929501388803,3174479270738002114,585996066071044128,2369065125413782274,446807305190760480,193658521418488816,3485854212852570926,16392543327262728222,1959631815331364336,16184867385795354675,17415560703276491570,2175261717869297926,3474459901382202079,3459240186514244371,3476268958750027803,16068896453228027934,9312864320539854611,873911773661544642,13982595475736228066,15840001221349866784,5971499339840286763,16946476481586343422,1140166267515614898,15185328891158671314,2168223594135674635,1246108419243133723,12804316161454580043,84173198020656625,16069172353099110848,1016567627667673394,3101876094216812789,12756940393514992124,89519784854311428,3111441709946383888,7723605957200359425,16068916314272703488,4755871584927894803,4701830863288316384,16149417062001826561,3099635498687918145,306249301623849024,1023443307449041198,16230399267196646436,3748160832937289140,3869536900035343798,5094234468743754827,6575731643032658752,16078963586256712027,4853545330365700544,6570262862591222875,4910034372291605595,12984797309418816326,14991078739923023189,16159760166573580293,4925601123712377888,12889938763655938530,6918288043086797653,1968429739028987952,4612869652815631796,5999430525046230578,4630336210663224347,6060473691744707635,3080707491666965317,4838471407487829428,2715721441730367040,4765988946692482139,4766010946230694996,5996087024797561190,16376050748146713347,4846740877527548672,7220874679432794595,16378186544890045291,4930076149981384640,2595256615357334321,4774730683055878948,4842500052599705136,3755496407094202801,3687959204111594551,3755496706249999156,5022713440345207875,2805762234790200116,4324318965093109249,2386399947334287708,144154630496967712,3708281305139613120,13915050687898729472,7196808287734542341,52932620876701744,2365007399732052060,12915761913053184512,13849166997803250097,36066193334870049,16292671265964040194,16285581402085395969,3521844655578816001,153368825541288448,16357478471636923107,3474298633467323249,3633894944937807408,12915764286509167134,4468470238163251969,217072202808307715,158242676400852928,301745839418705422,7017459667148279856,7260068556634457697,4629735738762806123,4806011521748435715,17415740674983136523,15906959122408200493,3605988420885394416,803243881941545522,5772449386179113486,3819337696428113744,12829386655531336451,802271788957442614,8505947437204124449,1514127794660126902,17415895528418517553,15794388534897404205,12830204782426393435,6078552225417943840,3977032654982437716,1682964660306252977,9057690022925775691,1374524895164189489,3977262634323626803,12769729535811541790,3531158273664639412,4595278782484648195,5417320393405582097,1400076201114172854,16366383471974878739,1158003556856500753,3666329430660094399,3535821656789487666,12890167531624665873,1239655238574685681,10037172343497526067,2157420085745957515,10455527695559893299,12912715071777272091,3621441880420380945,2464061777922695755,2543165138461137715,16365556695347438003,3626028753975188256,16071949800759767849,2173148654760334883,13196636640991371779,2464385929355402033,2158654796181091091,11237907425404498315,16073711249554135825,2031487584984838306,2385838060180944049,6188821220379669323,6207050256154842395,3864991296253058898,6581082090437457214,5418446470343943164,4747642191076795776,302656248051130112,3536174572101370910,4773889556837575428,5404359136370507778,4630336210721771012,4846788285659350016,16160041645847470126,4629775505854496832,850066740081636352,12682986817309422091,2449970520459042640,17418555424750240288,13101165634283969069,12908179313855099056,1011943988164342320,12927073498628348962,815208942074012464,4463405124580811743,12840619268193192914,13178163586598576304,811278986886909488,5926157326381419404,12979970359146187531,818488731503800752,2356045888524868363,5425490731189087835,12696127507342946739,3679972352052976445,12811612570810347281,18204500866169515509,5409750161288153905,3608345696886911763,1971199895140187151,13020719793024786278,16158856521881470389,18315559189666259024,15942180496818393312,1517167394769846096,14600475169017936,12849348101801899291,2689268960554257922,16093619317256422669,6043868849174696755,16145173698146644192,1013221959634125152,144693544111050250,4845300619817124398,12826287476642099680,11389550460172812294,70700782872354764,2246716759316029483,16140040300973061600,251530019]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w8,w0,w3,w11,w33,w27,w47,w133],[w8,w0,w3,w11,w33,w47,w57,w133],[w102,w8,w0,w3,w11,w33,w47,w133],[w151,w8,w0,w3,w11,w33,w47],[w8,w0,w3,w11,w33,w47,w75,w133],[w8,w0,w3,w11,w47,w75,w133],[w76,w8,w0,w3,w11,w47,w133],[w113,w8,w0,w3,w11,w33,w47,w133],[w250,w8,w0,w3,w11,w33,w47],[w8,w63,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w352,w133],[w58,w8,w0,w3,w11,w47,w57,w133],[w102,w58,w8,w0,w3,w11,w47,w133],[w151,w58,w8,w0,w3,w11,w47],[w359,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w73,w57,w133],[w102,w8,w0,w3,w11,w73,w133],[w8,w0,w3,w294,w11,w47,w133],[w79,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w47,w73],[w8,w104,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w55,w47,w133],[w8,w0,w310,w3,w11,w47,w133],[w50,w8,w0,w3,w11,w57,w133],[w151,w50,w8,w0,w3,w11,w47],[w8,w0,w3,w11,w345,w47,w133],[w8,w0,w3,w11,w295,w47,w133],[w8,w0,w3,w46,w11,w57,w133],[w151,w8,w0,w3,w46,w11,w47],[w148,w8,w0,w3,w11,w47,w133],[w8,w362,w3,w11,w47,w57,w133],[w109,w8,w0,w3,w11,w47,w57,w133],[w109,w8,w3,w11,w47,w57,w133],[w109,w8,w3,w11,w47,w133],[w82,w8,w0,w3,w11,w47,w57,w133],[w82,w8,w0,w3,w11,w47,w133],[w96,w8,w0,w3,w11,w57,w133],[w151,w8,w0,w3,w11,w47,w57],[w273,w8,w0,w3,w11,w47,w57],[w8,w337,w0,w3,w11,w47,w133],[w8,w0,w3,w272,w11,w47,w133],[w151,w96,w8,w0,w3,w11,w47],[w8,w269,w0,w3,w11,w47,w133],[w8,w0,w3,w114,w11,w47,w133],[w151,w102,w8,w0,w3,w11,w47],[w8,w147,w0,w3,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 654) (nx := stop_x_7) (decHints stop_P 4092 [195119193170642512,2513043785538457611,1017816687003688992,5886219144650567776,5766017862821872923,6182380357704408833,10317167149104640991,2669881262637920480,2368935049933223179,13836471125429968720,177362233796734473,4472005024565703426,3226146602393711186,144294674496103691,2683585741263609861,5345194071329473067,1373045875122745387,1010299477178823088,12915743329297117187,15132660463346524162,11536239688956387536,11736265377513135872,12623009269785832949,156447456555565570,2513045984608652576,16195856806894772256,7651036748923162784,17296921805488870860,2669880337154228013,3737799540602696971,14924075079372296,2676229938909077660,6945958415560499243,3100553965111506535,6197124660943941735,14354702877462769248,8774431570439353857,43911959129645792,9254900215726224351,1216098207586003750,16150717642299158560,16573281954300026914,16622226229640453633,3225989372231876097,6467268243735520523,95103506776645744,3310157832416059163,229126944664379599,16285052827959691790,12732241306338729990,11530127592940110368,11736282969732734720,16081773783607422456,153351231811748354,2513045984606554912,16209367605776883744,9249141166147952800,13199479586502533150,629428591146491788,2316312850440988088,4463631660293947880,9224312412393919284,6558736401453417090,612720712879317983,17296079888721643582,7453490783245587517,8509102235727581296,13386394666680743446,4464869768458930629,2050090434448271074,2349782824134912864,22524861658505334,4890628390418252982,156260453691305478,6918687917242123534,16365502565767458820,6398105300472033360,5023115436249857525,4469897256575980981,43910441373794818,6467261609187229764,10221835540579295,5765735807269617746,19422056325066768,13520614338636750339,16160397468773322242,11834879554579612224,288300899551297540,2639114141502014468,18616991048811956,2619787981636387807,6209887743126840560,4882711005470946015,163735265179993090,13958348510341497376,4115043840624386710,1987090609998268713,660103939852151176,8174474988504191457,12211819470244221369,1267224642235512471,7380997063524653337,4465773957229579769,8575388184660205492,7383202331308132102,11268129856086767207,1109704514325224475,1958505868778432364,12961488509601860427,702591346018680929,16150023129979436528,1275371002469034848,8193490526794561299,12687538567318811104,1952593357003938289,3479885978342590737,3680347997754994971,10377769089877541680,4654752601436325040,4674828900768176987,10664594565769715456,4612816327928257307,5022327240909923328,4674807065657617993,9803777838019527392,18087250822889508,4612882579204211739,10455981330723183385,4115043222277403058,10511437304029099296,2169468499004928539,17357357871330865584,16071636427444181549,1986180894663837584,121599049133000987,16071406439396935945,2348908703164401552,17573744219117665786,10538978555381752385,2602959793489585183,8891264548915884927,7362814777297407954,10339043868361587579,15203346074601891764,12837835858291192367,3035991309594799063,10431530770927098514,54955754478453727,1382902163692666361,1022564716869938190,13916440737124266209,3462731341589777942,225497753704077361,13958593766145223729,4087213688651956662,1361117023655112979,1211995309456752947,16073765937063603696,3310449961018978899,337788469926102010,12830774240534534595,2037102521181484724,702572265869607395,2162574104116463442,17338941042444140771,5427735187301225789,4463826271783100640,4914342206414172789,17312646487482818304,288987128202805356,288300762145240100,288268739675439428,3521890431346410528,16159162029599506504,4630545120507461698,12916328444284829760,12804660855261565716,1382890081919238260,3665650438289496512,1284334219649175832,1158269851719107760,4468468741548741451,21111598714527826,6043596867685274591,11720814443962638860,11791315056795705995,3041252609822964363,16092836990114847378,2173360512594228819,13416376809931022899,2531668609296738488,11685312849841955616,1158324105503825824,229986165201112577,4996446906548449,229751965787230227,216455434023670334,12695929993050489150,2377956807515611140,16068864571685789729,1238491025752588657,937838352173019139,1143947496893121134,16154447652806385712,296679243681636384,3099727037318055694,307850336582778944,3336415117070152420,4612844920867143904,3459297381726494212,11548402683685651460,4773888448734838788,16159817063614120000,10030642546181013569,2619760450958541707,297484021505647620,5332439943356628996,9016547535090049248,3552038775593858914,15235966517535715585,3319265842111610999,2130045932354870775,9013850301264916855,1639659848398140951,7151144282201396758,1290230054672129917,6043737155777843558,8436674963654973406,1684594136431293873,17731991280443791201,5409211698377782589,16528598882271513361,17664936490952979985,1563032697485723197,18184221035852600758,17631627044261157733,141418254314130177,3473682900995740515,6931886532886475955,12921784000903702067,13902862127977417521,12925862318434372451,3908493233993332321,16076502901257418270,3797470518494310755,16387274456280808463,8531849000991942497,8315664952944191331,1970980005084541413,3831774262491985526,13897895382707682803,3330260412554751327,16139901434207461175,4463546012674176099,6788247472028369750,11321476735585869595,16102468932418612727,16084391861950820530,4890657902122090432,8300611916328016696,7196748893052072759,17533440328241065526,7256231613294514493,5901779776943694816,5985268777755151989,5936834271536767967,1947631425131279886,16081041023043645008,17345723775605999459,3849215815438767482,537376533709577995,1010867948618074960,12732537064763052034,13838267658315772144,16102486524573013257,195012539824845234,382816691681276060,1009565735654722331,13188522131023475679,7196471399660465664,4931511977940004875,12817314925424936027,4643283647328347268,288301020495486560,4612500165018463808,329622522238616032,4465886563456532548,3316250605646758086,12746509494866955083,5766780909725925319,7124549076304025807,6519940310933944249,18428981729512021199,13092057579488223549,6250928508150202311,4464021468268471741,4465231111484194918,3737796424346083524,11889678987038773772,7112998794568796837,13069378727021597878,7515183062634902706,7383214767099701038,1431974766800447079,7381653047030564019,17869265617743718140,14212791320998921789,3110709976107480613,16153052225540008810,1225004447565880848,1716679785682310935,17807269443343052843,3530841379378853464,1009477203310769782,1585497132805209590,3314937664102211088,15437758983990870278,5622093982850881024,7730783259264399,5854099446659473451,12733281296654017248,148058715508834485,71496851932777991,5648603565995066404,288300762143056896,4776630687167873088,297241974059304027,17312365041184734238,4612812201394192540,4746866438746438446,16786289320559616736,3522111986679754977,16242497180703535633,1491556796092973344,86156296918860590,16362442836533965592,4126386993128927670,12912349218148659985,792971165615831220,7561739013638091231,16073658438386825489,337938003514110898,1383326687807216433,16357971177753477938,662031003388080128,10605979018503315507,3481528979345506824,10390649822874961072,628826690118803370,13417077624209955587,2567978891633992616,18204992957298112800,5767063856492359904,1431916234534527749,3696104016561092023,5767475960932281866,17900589225337397258,12411823944767305501,17776246842887250655,17125114002608143024,1431876958652247103,7713657962866198200,4890780775257631500,18186625643659386762,714301]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 286 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w8,w0,w4,w3,w11,w47,w133],[w5,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w6,w11,w47,w133],[w7,w8,w0,w3,w11,w47,w133],[w65,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w18,w47,w133],[w127,w8,w0,w3,w11,w47,w133],[w64,w8,w0,w3,w11,w47,w133],[w249,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w53,w133],[w177,w8,w0,w3,w11,w47,w133],[w129,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w137],[w8,w0,w3,w19,w11,w47,w133],[w8,w3,w19,w11,w47,w133],[w42,w8,w3,w11,w47,w133],[w8,w0,w3,w11,w23,w47,w133],[w48,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w56,w133],[w224,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w33,w47,w133],[w58,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w11,w47,w73,w133],[w50,w8,w0,w3,w11,w47,w133],[w8,w0,w3,w46,w11,w47,w133],[w8,w0,w3,w11,w47,w57,w133],[w96,w8,w0,w3,w11,w47,w133],[w102,w8,w0,w3,w11,w47,w133],[w151,w8,w0,w3,w11,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 286) (nx := stop_x_8) (decHints stop_P 2906 [7740305334504700849,3760250735597572337,3661671898806956817,3513142790285499420,9308431094371261489,2035115862702100931,3400713921366323953,1982546143657282357,12912296992561019679,1005205549160281782,7740301150941571885,12809332392488714691,17420420028448228225,3797409960450896833,15572381754175724600,1995494561102916382,13164920096547385627,1374455581705483035,1959416699739551459,16083329756999398171,1111032520104129488,3353980749602012093,13344090392165687227,1006673203687907835,14321235416797923405,13164530026280631435,1510588580175295478,9707148438432001899,10191571790368083643,17650144311955963836,17392626823668629103,18406013353155829587,13295959253684801317,5725190302666883558,9824029426756673412,13915021900416314219,13480629243972643601,5409245071723372475,13527266590347835889,9431080279040790726,16265624928545979323,13554651536436607906,9807201812171882264,1689164876907006140,9340895947094035960,12762077374297390001,18136137240208672774,12806840269331791117,13476652502346303492,18139285557130174168,13486875578108457381,405073482728127233,8349694256772814256,25911022576656400,13511350562384251999,11960359637511960668,1006079355732868027,10259125003899207549,18401580806914678620,17710492793344842868,17777328158105361479,14422485089589664790,9189746739907167685,17913053438418625272,17360164801203426077,16715727801977306934,14552755251947778527,16115286288837582328,9562058860477149505,13663741410655702079,13527432690697928902,2023596034088441521,2160526845484121009,14464431409198128996,4746535286001613755,895015281539267352,1995905995246646961,13520617426238812667,1941345007375728561,11736671938643096059,1175967247269609393,16139519464230821815,12799787684079511760,14246768827051238655,2674558188075555841,16089966994459210224,2158721615773168465,2159566041508606053,9786567225692343189,55938005697212653,13511626108839327160,11509999808900217600,3099479005189766078,5899442630554727087,411428475142617855,12697369140514643803,387836258438480562,2157354092570205998,2157232815186677638,12951027686249791654,12919485247586519862,14275835437970933428,4307775624178393567,12967585155460828747,5418237029414465764,12928480785290462027,12761824416429632900,3797461463223876379,3796933553106918330,12818171648101200177,1960316940861251057,12914814424790168031,12270959554369887732,13948478044876796383,5456986511450660630,8861417983106030513,17390923392027254689,7562044180750186269,11609178889390568161,8205396785988289713,1759823299347924767,1258497412732846559,1680369852397748703,16116866899764216287,9340924929812771713,7715990736216987322,2160522853854482881,2160526817466495304,18136391652384420184,7714884671275900173,12802638295816047546,1493983118467644187,9808270093962582970,17413200883047996913,12799624801632063914,9869387137415576260,14625181106769211159,12298501502054555415,15050831055174286767,13273994087309208377,13020893560761294321,8727400709855190516,1744779178738496691,17430603031579136307,18029241578414191416,1842499125379172637,12186161934530450251,12264176014037475099,4147721021791357747,13771932256896314158,13486868817371668987,931414480988649391,2445673115160611947,894822604872551531,17446919796282039915,17446674605189101853,13833633941681217514,7740031829486279664,3513384314799524971,13547667439929639708,2157818171526687682,17662554376108728186,16082930564724656883,9370878579030305744,2432801562856007810,2028908753736286988,4322262034007204034,2158035876295986114,3797128448697287578,3375478864667734556,18054711144575255147,3513418835400317469,18142958854949319203,5747437145176153195,2158789285911661303,14812865894338912136,16121902469060026240,16770432806697074865,17420681880429862385,14686484133414116475,12817116963316560065,15050899876748140023,13261988783570600139,12738075033143259334,7740426304817115334,1941173871612574856,13367211146586928303,14469236538410298244,17632129427297582219,13167629068947668907,7724636012205867206,17892620016758574875,2031620116379849757,12114116138703306587,7772383871035534131,7713658369902817731,17705307219948585835,6594145307776981979,12928545022539415231,15928654869255106790,14929928967456320363,2033010114470038320,16076755564243389547,126597472940982977,13164162568614436616,5418323259855948550,3585827927612633216,5183650176546376811,14028777364313538703,14317439158788752048,14054726644895494144,3466432521604697648,17081573052180722400,12768200892914600960,2157619981726658324,14072362870810915622,5418125481288473649,13164920223141272625,12818171750805367604,1376724016128793841,3705172992502996024,2032444268416372555,3514697446427660739,3941611987916994227,13480597067725359928,12946755952798119091,12951259565251592628,7725985319073150132,1950391864546309811,17371706707686794993,2031487580954637158,3941525096542319793,13028662063553491787,13164920775031660017,5419153387897008950,3436792779203439467,1799046217300967638,13172785852790586112,18334680985820974859,13732002114783272822,18141554538418593538,15978502925350406941,7713852785576816640,3099830098764812736,2234663959523754027,613299597531427315,1139655941629989343,17857299510723419632,16070172572198498520,13533843575056207824,2286421421226197190,843051854602247667,2235674040072952683,706838593523944387,7712045476982420255,18140599440459651968,368724106494917846,16119789830808215024,16069617053646654353,6557448159645925600,1063376569725464667,997550749275663147,1049069123147645116,3110580779109900511,8376621110035330224,17417020051808025544,8913100543781984029,17590933490683834975,13554570306324466205,12961839877883214875,1982078301429154230,13295954910412310603,17805859107055449265,16076511593159405085,2157702644319089889,16087407758429517918,7741942963372984033,4026744821850336027,12919477901245264203,16275810364837638582,9477889058077887288,1999900812908377779,1246148416369172248,14057057281307261871,14464584413042920219,3713275859871840315,18060757541250441035,5452483313984281,17314946050651189579,142693176767086902,12928427477834870859,3467261621363043124,337911663526182915,3318577549544528686,13260480126581519539,12703305105721400820,17631648620511883268,12103314555266184963,5437566544137647215,8914677322510397919,13834015567796468303,16116400311096003440,13816845318067894193,13023441775998279156,8125041144633187572,2157720040578435868,2159970684333317951,8278143282527050829,16107081149993492299,5448401497012172273,16481889808501825355,13326679050020523507,16081874568517574516,11465601455309554128,12618514113632078955,2043344554009370096,860714229369778624,16120343818972693279,17705909289786802640,3593591539823392593,13219393536732424186,207410785524067076,846495908030685663,12703347553136391600,8409030067102810802,3318572708105861999,1491538868070960896,12928492787954741727,17230193522883382068,3589614417496618163,7723891840348539723,12773599507873891507,1246147511156072209,1491556515875885535,1022652692777606643,1992545631482884939,5418309609395535503,12919600215361796771,17349751306798889636,877756676875943981,894822608641330283,8499805413758995563,2157595718095495165,18279891113876774822,12736398247280274328,15043905972693545158,2161688032517627391,17428928487508409710,68482493688]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w8,w0,w3,w11,w47,w133]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 64 [17595489031066291980,12823208234700487825,931651339862408511,5747139370793618303,17348216563540619469,2165267083706698961,13848495126685294524,18325126044806149115,868330430689988403,4170176196958767]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18351882632849958917
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [3, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 18) (p3 := 26) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127221__k13

theorem PEqualNP.Outside.V_meta_127221__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18351882632849958917 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18351882632849958917 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127221__k13.upper, PEqualNP.Outside.V_meta_127221__k13.lower⟩
